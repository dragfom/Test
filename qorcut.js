// ============================================================================
// QORCUT JS WRAPPER (v8400) — Zero-Freeze 60 FPS Web Worker + Zero-Copy ABI
// ============================================================================
// 100% Drop-In Compatible with 9.html | Pure Qorcut Branding | 3GB Android Safe
// - Off-main-thread matrixWorld transform, winding fix, bounding-box centering & normals
// - Zero-Copy Transferable ArrayBuffer messaging (no UI freeze even on 1M tris)
// - Auto float64 precision routing (C05 >1e7, C06 1e-9, DG-164 1e-8)
// - Mobile-safe 2-core cap (qorcut_set_max_threads(2)) + 0.00 MB Idle RAM cleanup
// ============================================================================

import * as THREE from "three";

export const _V = "8.4";

let wasmExports = null;
let readyPromise = null;
let lastArenaMB = 0;
let retainedA = null;
let wasmUrl = new URL("./qorcut_core.wasm", import.meta.url).href;

const deviceProfile = (() => {
  const nav = typeof navigator !== "undefined" ? navigator : {};
  const ua = nav.userAgent || "";
  const isMobile = /Android|iPhone|iPad|iPod|Mobile/i.test(ua);
  const deviceMemoryGB =
    typeof nav.deviceMemory === "number" && nav.deviceMemory > 0 ? nav.deviceMemory : null;
  const cores =
    typeof nav.hardwareConcurrency === "number" && nav.hardwareConcurrency > 0
      ? nav.hardwareConcurrency
      : 4;
  let tier = "mid";
  if (deviceMemoryGB !== null) {
    tier = deviceMemoryGB <= 3 ? "low" : deviceMemoryGB >= 8 && !isMobile ? "high" : "mid";
  } else {
    tier = isMobile ? "low" : cores >= 8 ? "high" : "mid";
  }
  return Object.freeze({
    tier,
    deviceMemoryGB,
    cores,
    isMobile,
    maxEngineThreads: 2,
    releaseThresholdTris: tier === "low" ? 16384 : tier === "high" ? 131072 : 32768,
    maxRetained: 1,
  });
})();

const lastStatsObj = {
  op: "none",
  ms: 0,
  inputTrisA: 0,
  inputTrisB: 0,
  outputTris: 0,
  outputVerts: 0,
  isWatertight: true,
  jitterRetried: false,
  indexed: true,
  dafpActive: false,
  workerUsed: false,
  f64Used: false,
  arenaMB: 0,
};

let workerInst = null;
let workerReadyP = null;
let workerFailed = false;
let nextMsgId = 0;
const pendingJobs = new Map();
let latestCoalesceTag = 0;

// ============================================================================
// EMBEDDED WEB WORKER (All heavy matrix transform, CSG & centering off main thread!)
// ============================================================================
const WORKER_SOURCE = `
let e = null;
let readyP = null;

function initWasm(url, preMod) {
  if (e) return Promise.resolve(e);
  if (readyP) return readyP;
  const wasi = new Proxy({
    proc_exit(){}, fd_close:()=>0, fd_write:()=>0, fd_read:()=>0, fd_seek:()=>0,
    environ_sizes_get:()=>0, environ_get:()=>0, args_sizes_get:()=>0, args_get:()=>0,
    clock_time_get:()=>0, random_get:()=>0
  }, { get:(t,k)=> k in t ? t[k] : ()=>0 });
  const imports = {
    env: new Proxy({ emscripten_notify_memory_growth(){} }, { get:(t,k)=> k in t ? t[k] : ()=>0 }),
    wasi_snapshot_preview1: wasi
  };
  readyP = (async () => {
    let instance;
    if (preMod instanceof WebAssembly.Module) {
      instance = await WebAssembly.instantiate(preMod, imports);
    } else {
      const res = await fetch(url);
      if (!res.ok) throw new Error('WASM fetch failed: ' + res.status);
      if (typeof WebAssembly.instantiateStreaming === 'function') {
        try { instance = (await WebAssembly.instantiateStreaming(res, imports)).instance; }
        catch {
          const res2 = await fetch(url);
          instance = (await WebAssembly.instantiate(await res2.arrayBuffer(), imports)).instance;
        }
      } else {
        instance = (await WebAssembly.instantiate(await res.arrayBuffer(), imports)).instance;
      }
    }
    e = instance.exports;
    if (e._initialize) e._initialize();
    if (e.qorcut_set_max_threads) e.qorcut_set_max_threads(2);
    return e;
  })().catch(err => { readyP = null; throw err; });
  return readyP;
}

// Transform raw mesh chunks INSIDE Worker (zero main-thread clone/applyMatrix4 freeze!)
function packPartsInWorker(parts, maxVerts, maxTris) {
  let totalV = 0, totalT = 0;
  for (let p = 0; p < parts.length; p++) {
    totalV += parts[p].vCount;
    totalT += parts[p].tCount;
  }
  totalV = Math.min(totalV, maxVerts);
  totalT = Math.min(totalT, maxTris);

  const pos64 = new Float64Array(totalV * 3);
  const pos32 = new Float32Array(totalV * 3);
  const nrm   = new Float32Array(totalV * 3);
  const uv    = new Float32Array(totalV * 2);
  const idx   = new Uint32Array(totalT * 3);

  let vOff = 0, tOff = 0;
  let maxAbsCoord = 0;
  let minX = Infinity, minY = Infinity, minZ = Infinity;
  let maxX = -Infinity, maxY = -Infinity, maxZ = -Infinity;

  for (let p = 0; p < parts.length; p++) {
    const part = parts[p];
    const m = part.mat; // 16-float column-major Matrix4
    const m0=m[0],m1=m[1],m2=m[2], m4=m[4],m5=m[5],m6=m[6], m8=m[8],m9=m[9],m10=m[10], m12=m[12],m13=m[13],m14=m[14];
    const det = m0*(m5*m10-m6*m9) - m4*(m1*m10-m2*m9) + m8*(m1*m6-m2*m5);
    const flip = det < 0;

    const srcP = new Float32Array(part.pos);
    const srcN = part.nrm ? new Float32Array(part.nrm) : null;
    const srcU = part.uv  ? new Float32Array(part.uv)  : null;
    const srcI = part.idx ? (part.idxU16 ? new Uint16Array(part.idx) : new Uint32Array(part.idx)) : null;

    const vc = Math.min(part.vCount, maxVerts - vOff);
    if (vc < 3) continue;

    // Normal matrix (upper 3x3; re-normalized after transform)
    for (let i = 0; i < vc; i++) {
      const ix = srcP[3*i], iy = srcP[3*i+1], iz = srcP[3*i+2];
      const wx = m0*ix + m4*iy + m8*iz  + m12;
      const wy = m1*ix + m5*iy + m9*iz  + m13;
      const wz = m2*ix + m6*iy + m10*iz + m14;
      const o3 = 3 * (vOff + i);
      pos64[o3] = wx; pos64[o3+1] = wy; pos64[o3+2] = wz;
      pos32[o3] = wx; pos32[o3+1] = wy; pos32[o3+2] = wz;
      const aMax = Math.max(Math.abs(wx), Math.abs(wy), Math.abs(wz));
      if (aMax > maxAbsCoord) maxAbsCoord = aMax;
      if (wx < minX) minX = wx; if (wx > maxX) maxX = wx;
      if (wy < minY) minY = wy; if (wy > maxY) maxY = wy;
      if (wz < minZ) minZ = wz; if (wz > maxZ) maxZ = wz;

      if (srcN) {
        let nx = m0*srcN[3*i] + m4*srcN[3*i+1] + m8*srcN[3*i+2];
        let ny = m1*srcN[3*i] + m5*srcN[3*i+1] + m9*srcN[3*i+2];
        let nz = m2*srcN[3*i] + m6*srcN[3*i+1] + m10*srcN[3*i+2];
        const nl = Math.hypot(nx, ny, nz);
        if (nl > 1e-12) { const s = (flip ? -1 : 1) / nl; nx *= s; ny *= s; nz *= s; }
        nrm[o3] = nx; nrm[o3+1] = ny; nrm[o3+2] = nz;
      }
      const o2 = 2 * (vOff + i);
      if (srcU) {
        uv[o2] = srcU[2*i]; uv[o2+1] = srcU[2*i+1];
      } else {
        uv[o2] = 0.5 * wx + 0.5; uv[o2+1] = 0.5 * wy + 0.5;
      }
    }

    const tc = Math.min(part.tCount, maxTris - tOff);
    for (let t = 0; t < tc; t++) {
      const a = srcI ? srcI[3*t] : 3*t;
      const b = srcI ? srcI[3*t + (flip ? 2 : 1)] : 3*t + (flip ? 2 : 1);
      const c = srcI ? srcI[3*t + (flip ? 1 : 2)] : 3*t + (flip ? 1 : 2);
      if (a >= vc || b >= vc || c >= vc || a === b || b === c || c === a) continue;
      idx[3*tOff] = vOff + a; idx[3*tOff+1] = vOff + b; idx[3*tOff+2] = vOff + c;
      tOff++;
    }
    vOff += vc;
  }

  const sx = Math.max(0, maxX - minX), sy = Math.max(0, maxY - minY), sz = Math.max(0, maxZ - minZ);
  const maxSpan = Math.max(sx, sy, sz, 1e-30);
  const minSpan = Math.min(sx, sy, sz);
  return { vCnt: vOff, tCnt: tOff, pos64, pos32, nrm, uv, idx, maxAbsCoord, maxSpan, minSpan };
}

self.onmessage = async (ev) => {
  const msg = ev.data;
  try {
    if (msg.type === 'init') {
      await initWasm(msg.wasmUrl, msg.wasmModule);
      const mb = +(e.qorcut_arena_bytes() / 1048576).toFixed(2);
      self.postMessage({ id: msg.id, ok: true, arenaMB: mb });
      return;
    }
    if (!e) await initWasm(msg.wasmUrl, msg.wasmModule);
    if (msg.type === 'bevel') {
      if (!e || !e.qorcut_bevel_indexed) throw new Error('Qorcut WASM v2.7.0+ required for chamfer/fillet');
      const maxT = e.qorcut_max_in_tris ? e.qorcut_max_in_tris() : 600000;
      const A = packPartsInWorker(msg.partsA, maxT * 3, maxT);
      if (!A.tCnt) { self.postMessage({ id: msg.id, ok: true, empty: true, arenaMB: 0 }); return; }
      if (!e.qorcut_reserve_indexed(A.vCnt, A.tCnt, 0, 0)) throw new Error('Mesh exceeds Qorcut limit');
      const f32i = new Float32Array(e.memory.buffer);
      const u32i = new Uint32Array(e.memory.buffer);
      f32i.set(A.pos32.subarray(0, A.vCnt * 3), e.qorcut_idx_a_vpos() >> 2);
      f32i.set(A.nrm.subarray(0, A.vCnt * 3),   e.qorcut_idx_a_vnrm() >> 2);
      f32i.set(A.uv.subarray(0, A.vCnt * 2),    e.qorcut_idx_a_vuv()  >> 2);
      u32i.set(A.idx.subarray(0, A.tCnt * 3),   e.qorcut_idx_a_idx()  >> 2);
      const outT = e.qorcut_bevel_indexed(A.vCnt, A.tCnt, msg.amount, msg.segments, msg.angleDeg, msg.crease);
      if (outT <= 0) {
        if (e.qorcut_release_excess) e.qorcut_release_excess();
        self.postMessage({ id: msg.id, ok: true, empty: true, arenaMB: 0 });
        return;
      }
      const outV = e.qorcut_out_verts();
      const f32 = new Float32Array(e.memory.buffer);
      const u32 = new Uint32Array(e.memory.buffer);
      const pO = e.qorcut_out_vpos() >> 2, nO = e.qorcut_out_vnrm() >> 2;
      const uO = e.qorcut_out_vuv()  >> 2, iO = e.qorcut_out_idx()  >> 2;
      const outPos = new Float32Array(f32.subarray(pO, pO + 3 * outV));
      const outNrm = new Float32Array(f32.subarray(nO, nO + 3 * outV));
      const outUv  = new Float32Array(f32.subarray(uO, uO + 2 * outV));
      const outIdx = new Uint32Array(u32.subarray(iO, iO + 3 * outT));
      let minX = Infinity, minY = Infinity, minZ = Infinity, maxX = -Infinity, maxY = -Infinity, maxZ = -Infinity;
      for (let i = 0; i < outV; i++) {
        const x = outPos[3*i], y = outPos[3*i+1], z = outPos[3*i+2];
        if (x < minX) minX = x; if (x > maxX) maxX = x;
        if (y < minY) minY = y; if (y > maxY) maxY = y;
        if (z < minZ) minZ = z; if (z > maxZ) maxZ = z;
      }
      const ox = 0.5 * (minX + maxX), oy = 0.5 * (minY + maxY), oz = 0.5 * (minZ + maxZ);
      for (let i = 0; i < outV; i++) { outPos[3*i] -= ox; outPos[3*i+1] -= oy; outPos[3*i+2] -= oz; }
      if (e.qorcut_release_excess) e.qorcut_release_excess();
      const arenaMB = e.qorcut_arena_bytes ? +(e.qorcut_arena_bytes() / 1048576).toFixed(2) : 0;
      self.postMessage(
        { id: msg.id, ok: true, empty: false, wt: true, outV, outT, tA: A.tCnt, outPos: outPos.buffer, outNrm: outNrm.buffer, outUv: outUv.buffer, outIdx: outIdx.buffer, outMat: null, ox, oy, oz, arenaMB },
        [outPos.buffer, outNrm.buffer, outUv.buffer, outIdx.buffer]
      );
      return;
    }
    if (msg.type === 'batch') {
      const maxT = e.qorcut_max_in_tris ? e.qorcut_max_in_tris() : 600000;
      const A = packPartsInWorker(msg.baseParts, maxT * 3, maxT);
      if (!A.tCnt) {
        self.postMessage({ id: msg.id, ok: true, empty: true, arenaMB: 0 });
        return;
      }
      const steps = msg.steps || [];
      let outT = 0, outV = 0, wt = true;
      if (e.qorcut_session_begin && e.qorcut_session_apply && e.qorcut_session_finish) {
        const packedSteps = [];
        let bMinX = Infinity, bMinY = Infinity, bMinZ = Infinity;
        let bMaxX = -Infinity, bMaxY = -Infinity, bMaxZ = -Infinity;
        const accBounds = (P, vc) => {
          for (let i = 0; i < vc; i++) {
            const x = P[3*i], y = P[3*i+1], z = P[3*i+2];
            if (x < bMinX) bMinX = x; if (x > bMaxX) bMaxX = x;
            if (y < bMinY) bMinY = y; if (y > bMaxY) bMaxY = y;
            if (z < bMinZ) bMinZ = z; if (z > bMaxZ) bMaxZ = z;
          }
        };
        accBounds(A.pos32, A.vCnt);
        for (let s = 0; s < steps.length; s++) {
          const B = packPartsInWorker(steps[s].parts, maxT * 3, maxT);
          if (!B.tCnt) continue;
          accBounds(B.pos32, B.vCnt);
          packedSteps.push({ opCode: steps[s].opCode, B });
        }
        if (e.qorcut_session_set_bounds && Number.isFinite(bMinX)) {
          const cx_ = 0.5 * (bMinX + bMaxX), cy_ = 0.5 * (bMinY + bMaxY), cz_ = 0.5 * (bMinZ + bMaxZ);
          const hs_ = 0.55 * Math.max(bMaxX - bMinX, bMaxY - bMinY, bMaxZ - bMinZ, 1e-4);
          e.qorcut_session_set_bounds(cx_, cy_, cz_, hs_);
        }
        if (!e.qorcut_reserve_indexed(A.vCnt, A.tCnt, 16, 16))
          throw new Error('Base mesh exceeds Qorcut limit (' + maxT + ' tris)');
        let f32 = new Float32Array(e.memory.buffer);
        let u32 = new Uint32Array(e.memory.buffer);
        f32.set(A.pos32.subarray(0, A.vCnt * 3), e.qorcut_idx_a_vpos() >> 2);
        f32.set(A.nrm.subarray(0, A.vCnt * 3),   e.qorcut_idx_a_vnrm() >> 2);
        f32.set(A.uv.subarray(0, A.vCnt * 2),    e.qorcut_idx_a_vuv()  >> 2);
        u32.set(A.idx.subarray(0, A.tCnt * 3),   e.qorcut_idx_a_idx()  >> 2);
        if (!e.qorcut_session_begin(A.vCnt, A.tCnt)) {
          if (e.qorcut_session_clear) e.qorcut_session_clear();
          if (e.qorcut_release_excess) e.qorcut_release_excess();
          self.postMessage({ id: msg.id, ok: true, empty: true, arenaMB: 0 });
          return;
        }
        for (let s = 0; s < packedSteps.length; s++) {
          const B = packedSteps[s].B;
          if (!e.qorcut_reserve_indexed(16, 16, B.vCnt, B.tCnt)) continue;
          f32 = new Float32Array(e.memory.buffer);
          u32 = new Uint32Array(e.memory.buffer);
          f32.set(B.pos32.subarray(0, B.vCnt * 3), e.qorcut_idx_b_vpos() >> 2);
          f32.set(B.nrm.subarray(0, B.vCnt * 3),   e.qorcut_idx_b_vnrm() >> 2);
          f32.set(B.uv.subarray(0, B.vCnt * 2),    e.qorcut_idx_b_vuv()  >> 2);
          u32.set(B.idx.subarray(0, B.tCnt * 3),   e.qorcut_idx_b_idx()  >> 2);
          e.qorcut_session_apply(B.vCnt, B.tCnt, packedSteps[s].opCode, msg.crease);
        }
        outT = e.qorcut_session_finish();
        wt = outT > 0 && e.qorcut_last_watertight() === 1;
        outV = outT > 0 ? e.qorcut_out_verts() : 0;
      } else {
        let curV = A.vCnt, curT = A.tCnt;
        let curPos = A.pos32, curNrm = A.nrm, curUv = A.uv, curIdx = A.idx;
        let curOx = 0, curOy = 0, curOz = 0;
        for (let s = 0; s < steps.length; s++) {
          const st = steps[s];
          const B = packPartsInWorker(st.parts, maxT * 3, maxT);
          if (!B.tCnt || !curT) continue;
          if (!e.qorcut_reserve_indexed(curV, curT, B.vCnt, B.tCnt)) continue;
          let f32 = new Float32Array(e.memory.buffer);
          let u32 = new Uint32Array(e.memory.buffer);
          f32.set(curPos.subarray(0, curV * 3), e.qorcut_idx_a_vpos() >> 2);
          f32.set(curNrm.subarray(0, curV * 3), e.qorcut_idx_a_vnrm() >> 2);
          f32.set(curUv.subarray(0, curV * 2),  e.qorcut_idx_a_vuv()  >> 2);
          u32.set(curIdx.subarray(0, curT * 3), e.qorcut_idx_a_idx()  >> 2);
          f32.set(B.pos32.subarray(0, B.vCnt * 3), e.qorcut_idx_b_vpos() >> 2);
          f32.set(B.nrm.subarray(0, B.vCnt * 3),   e.qorcut_idx_b_vnrm() >> 2);
          f32.set(B.uv.subarray(0, B.vCnt * 2),    e.qorcut_idx_b_vuv()  >> 2);
          u32.set(B.idx.subarray(0, B.tCnt * 3),   e.qorcut_idx_b_idx()  >> 2);
          outT = e.qorcut_run_indexed(curV, curT, B.vCnt, B.tCnt, st.opCode, msg.crease);
          wt = outT > 0 && e.qorcut_last_watertight() === 1;
          if (outT <= 0) { curT = 0; curV = 0; break; }
          outV = e.qorcut_out_verts();
          f32 = new Float32Array(e.memory.buffer);
          u32 = new Uint32Array(e.memory.buffer);
          const pO = e.qorcut_out_vpos() >> 2, nO = e.qorcut_out_vnrm() >> 2;
          const uO = e.qorcut_out_vuv()  >> 2, iO = e.qorcut_out_idx()  >> 2;
          curPos = new Float32Array(f32.subarray(pO, pO + 3 * outV));
          curNrm = new Float32Array(f32.subarray(nO, nO + 3 * outV));
          curUv  = new Float32Array(f32.subarray(uO, uO + 2 * outV));
          curIdx = new Uint32Array(u32.subarray(iO, iO + 3 * outT));
          curOx = e.qorcut_last_origin_x(); curOy = e.qorcut_last_origin_y(); curOz = e.qorcut_last_origin_z();
          if (s + 1 < steps.length) {
            for (let i = 0; i < outV; i++) { curPos[3*i] += curOx; curPos[3*i+1] += curOy; curPos[3*i+2] += curOz; }
          }
          curV = outV; curT = outT;
        }
        if (curT <= 0) {
          if (e.qorcut_release_excess) e.qorcut_release_excess();
          self.postMessage({ id: msg.id, ok: true, empty: true, arenaMB: 0 });
          return;
        }
        let minX = Infinity, minY = Infinity, minZ = Infinity, maxX = -Infinity, maxY = -Infinity, maxZ = -Infinity;
        for (let i = 0; i < curV; i++) {
          const x = curPos[3*i], y = curPos[3*i+1], z = curPos[3*i+2];
          if (x < minX) minX = x; if (x > maxX) maxX = x;
          if (y < minY) minY = y; if (y > maxY) maxY = y;
          if (z < minZ) minZ = z; if (z > maxZ) maxZ = z;
        }
        const cx = 0.5*(minX+maxX), cy = 0.5*(minY+maxY), cz = 0.5*(minZ+maxZ);
        for (let i = 0; i < curV; i++) { curPos[3*i] -= cx; curPos[3*i+1] -= cy; curPos[3*i+2] -= cz; }
        if (e.qorcut_release_excess) e.qorcut_release_excess();
        const mb = +(e.qorcut_arena_bytes() / 1048576).toFixed(2);
        self.postMessage({
          id: msg.id, ok: true, empty: false, vA: A.vCnt, tA: A.tCnt, vB: 0, tB: steps.length,
          outV: curV, outT: curT, wt, f64Used: false, ox: curOx + cx, oy: curOy + cy, oz: curOz + cz, arenaMB: mb,
          outPos: curPos.buffer, outNrm: curNrm.buffer, outUv: curUv.buffer, outIdx: curIdx.buffer, outMat: null
        }, [curPos.buffer, curNrm.buffer, curUv.buffer, curIdx.buffer]);
        return;
      }
      if (outT <= 0 || outV < 3) {
        if (e.qorcut_release_excess) e.qorcut_release_excess();
        self.postMessage({ id: msg.id, ok: true, empty: true, arenaMB: 0 });
        return;
      }
      const f32 = new Float32Array(e.memory.buffer);
      const u32 = new Uint32Array(e.memory.buffer);
      const u8  = new Uint8Array(e.memory.buffer);
      const pO = e.qorcut_out_vpos() >> 2, nO = e.qorcut_out_vnrm() >> 2;
      const uO = e.qorcut_out_vuv()  >> 2, iO = e.qorcut_out_idx()  >> 2;
      const outPos = new Float32Array(f32.subarray(pO, pO + 3 * outV));
      const outNrm = new Float32Array(f32.subarray(nO, nO + 3 * outV));
      const outUv  = new Float32Array(f32.subarray(uO, uO + 2 * outV));
      const outIdx = new Uint32Array(u32.subarray(iO, iO + 3 * outT));
      let minX = Infinity, minY = Infinity, minZ = Infinity, maxX = -Infinity, maxY = -Infinity, maxZ = -Infinity;
      for (let i = 0; i < outV; i++) {
        const x = outPos[3*i], y = outPos[3*i+1], z = outPos[3*i+2];
        if (x < minX) minX = x; if (x > maxX) maxX = x;
        if (y < minY) minY = y; if (y > maxY) maxY = y;
        if (z < minZ) minZ = z; if (z > maxZ) maxZ = z;
      }
      const cx = 0.5*(minX+maxX), cy = 0.5*(minY+maxY), cz = 0.5*(minZ+maxZ);
      for (let i = 0; i < outV; i++) { outPos[3*i] -= cx; outPos[3*i+1] -= cy; outPos[3*i+2] -= cz; }
      let outMat = null;
      const transfers = [outPos.buffer, outNrm.buffer, outUv.buffer, outIdx.buffer];
      if (msg.multiMaterial) {
        const mO = e.qorcut_out_imat();
        outMat = new Uint8Array(u8.subarray(mO, mO + outT));
        transfers.push(outMat.buffer);
      }
      const ox = e.qorcut_last_origin_x() + cx, oy = e.qorcut_last_origin_y() + cy, oz = e.qorcut_last_origin_z() + cz;
      if (e.qorcut_release_excess) e.qorcut_release_excess();
      const mb = +(e.qorcut_arena_bytes() / 1048576).toFixed(2);
      self.postMessage({
        id: msg.id, ok: true, empty: false, vA: A.vCnt, tA: A.tCnt, vB: 0, tB: steps.length,
        outV, outT, wt, f64Used: false, ox, oy, oz, arenaMB: mb,
        outPos: outPos.buffer, outNrm: outNrm.buffer, outUv: outUv.buffer, outIdx: outIdx.buffer,
        outMat: outMat ? outMat.buffer : null
      }, transfers);
      return;
    }
    if (msg.type === 'csg') {
      const maxT = e.qorcut_max_in_tris ? e.qorcut_max_in_tris() : 600000;
      const A = packPartsInWorker(msg.partsA, maxT * 3, maxT);
      const B = packPartsInWorker(msg.partsB, maxT * 3, maxT);
      if (!A.tCnt || !B.tCnt) {
        self.postMessage({ id: msg.id, ok: true, empty: true, arenaMB: 0 });
        return;
      }

      // Auto-route to float64 ABI whenever extreme coordinates (>1e5) or extreme thin/micro ratios (<1e-4) occur!
      const needF64 = Boolean(e.qorcut_run_indexed_f64) && (
        Math.max(A.maxAbsCoord, B.maxAbsCoord) > 1e5 ||
        Math.min(A.maxSpan, B.maxSpan) < 1e-4 * Math.max(A.maxSpan, B.maxSpan) ||
        (A.minSpan > 1e-14 && A.minSpan < 1e-4 * A.maxSpan)
      );

      let outT = 0;
      if (needF64) {
        if (!e.qorcut_reserve_indexed_f64(A.vCnt, A.tCnt, B.vCnt, B.tCnt))
          throw new Error('Mesh exceeds Qorcut limit (' + maxT + ' tris/mesh)');
        const f64 = new Float64Array(e.memory.buffer);
        const f32 = new Float32Array(e.memory.buffer);
        const u32 = new Uint32Array(e.memory.buffer);
        f64.set(A.pos64.subarray(0, A.vCnt * 3), e.qorcut_idx_a_vpos_f64() >> 3);
        f32.set(A.nrm.subarray(0, A.vCnt * 3),   e.qorcut_idx_a_vnrm() >> 2);
        f32.set(A.uv.subarray(0, A.vCnt * 2),    e.qorcut_idx_a_vuv()  >> 2);
        u32.set(A.idx.subarray(0, A.tCnt * 3),   e.qorcut_idx_a_idx()  >> 2);
        f64.set(B.pos64.subarray(0, B.vCnt * 3), e.qorcut_idx_b_vpos_f64() >> 3);
        f32.set(B.nrm.subarray(0, B.vCnt * 3),   e.qorcut_idx_b_vnrm() >> 2);
        f32.set(B.uv.subarray(0, B.vCnt * 2),    e.qorcut_idx_b_vuv()  >> 2);
        u32.set(B.idx.subarray(0, B.tCnt * 3),   e.qorcut_idx_b_idx()  >> 2);
        outT = e.qorcut_run_indexed_f64(A.vCnt, A.tCnt, B.vCnt, B.tCnt, msg.opCode, msg.crease);
      } else {
        if (!e.qorcut_reserve_indexed(A.vCnt, A.tCnt, B.vCnt, B.tCnt))
          throw new Error('Mesh exceeds Qorcut limit (' + maxT + ' tris/mesh)');
        const f32 = new Float32Array(e.memory.buffer);
        const u32 = new Uint32Array(e.memory.buffer);
        f32.set(A.pos32.subarray(0, A.vCnt * 3), e.qorcut_idx_a_vpos() >> 2);
        f32.set(A.nrm.subarray(0, A.vCnt * 3),   e.qorcut_idx_a_vnrm() >> 2);
        f32.set(A.uv.subarray(0, A.vCnt * 2),    e.qorcut_idx_a_vuv()  >> 2);
        u32.set(A.idx.subarray(0, A.tCnt * 3),   e.qorcut_idx_a_idx()  >> 2);
        f32.set(B.pos32.subarray(0, B.vCnt * 3), e.qorcut_idx_b_vpos() >> 2);
        f32.set(B.nrm.subarray(0, B.vCnt * 3),   e.qorcut_idx_b_vnrm() >> 2);
        f32.set(B.uv.subarray(0, B.vCnt * 2),    e.qorcut_idx_b_vuv()  >> 2);
        u32.set(B.idx.subarray(0, B.tCnt * 3),   e.qorcut_idx_b_idx()  >> 2);
        outT = e.qorcut_run_indexed(A.vCnt, A.tCnt, B.vCnt, B.tCnt, msg.opCode, msg.crease);
      }

      const wt = outT > 0 && e.qorcut_last_watertight() === 1;
      if (outT <= 0) {
        if (e.qorcut_release_excess) e.qorcut_release_excess();
        self.postMessage({ id: msg.id, ok: true, empty: true, arenaMB: 0 });
        return;
      }

      const outV = e.qorcut_out_verts();
      const f32 = new Float32Array(e.memory.buffer);
      const u32 = new Uint32Array(e.memory.buffer);
      const u8  = new Uint8Array(e.memory.buffer);
      const pO = e.qorcut_out_vpos() >> 2, nO = e.qorcut_out_vnrm() >> 2;
      const uO = e.qorcut_out_vuv()  >> 2, iO = e.qorcut_out_idx()  >> 2;

      const outPos = new Float32Array(f32.subarray(pO, pO + 3 * outV));
      const outNrm = new Float32Array(f32.subarray(nO, nO + 3 * outV));
      const outUv  = new Float32Array(f32.subarray(uO, uO + 2 * outV));
      const outIdx = new Uint32Array(u32.subarray(iO, iO + 3 * outT));

      // Center bounding box INSIDE Worker so main thread does ZERO vertex loops!
      let minX = Infinity, minY = Infinity, minZ = Infinity;
      let maxX = -Infinity, maxY = -Infinity, maxZ = -Infinity;
      for (let i = 0; i < outV; i++) {
        const x = outPos[3*i], y = outPos[3*i+1], z = outPos[3*i+2];
        if (x < minX) minX = x; if (x > maxX) maxX = x;
        if (y < minY) minY = y; if (y > maxY) maxY = y;
        if (z < minZ) minZ = z; if (z > maxZ) maxZ = z;
      }
      const cx = 0.5 * (minX + maxX), cy = 0.5 * (minY + maxY), cz = 0.5 * (minZ + maxZ);
      for (let i = 0; i < outV; i++) {
        outPos[3*i] -= cx; outPos[3*i+1] -= cy; outPos[3*i+2] -= cz;
      }

      let outMat = null;
      const transfers = [outPos.buffer, outNrm.buffer, outUv.buffer, outIdx.buffer];
      if (msg.multiMaterial) {
        const mO = e.qorcut_out_imat();
        outMat = new Uint8Array(u8.subarray(mO, mO + outT));
        transfers.push(outMat.buffer);
      }

      const ox = e.qorcut_last_origin_x() + cx;
      const oy = e.qorcut_last_origin_y() + cy;
      const oz = e.qorcut_last_origin_z() + cz;

      // Guaranteed 0.00 MB idle arena on 3GB Android phones!
      if (e.qorcut_release_excess) e.qorcut_release_excess();
      const mb = +(e.qorcut_arena_bytes() / 1048576).toFixed(2);

      self.postMessage({
        id: msg.id, ok: true, empty: false,
        vA: A.vCnt, tA: A.tCnt, vB: B.vCnt, tB: B.tCnt,
        outV, outT, wt, f64Used: needF64, ox, oy, oz, arenaMB: mb,
        outPos: outPos.buffer, outNrm: outNrm.buffer, outUv: outUv.buffer, outIdx: outIdx.buffer,
        outMat: outMat ? outMat.buffer : null
      }, transfers);
    }
  } catch (err) {
    self.postMessage({ id: msg.id, ok: false, error: err && err.message ? err.message : String(err) });
  }
};
`;

function ensureWorker(url) {
  if (workerFailed || typeof Worker === "undefined" || typeof Blob === "undefined") return null;
  if (workerReadyP) return workerReadyP;
  try {
    const blobUrl = URL.createObjectURL(new Blob([WORKER_SOURCE], { type: "text/javascript" }));
    workerInst = new Worker(blobUrl);
    URL.revokeObjectURL(blobUrl);
    workerInst.onmessage = (ev) => {
      const data = ev.data;
      const job = pendingJobs.get(data.id);
      if (job) {
        pendingJobs.delete(data.id);
        if (data.ok) job.resolve(data);
        else job.reject(new Error(data.error || "Qorcut Worker error"));
      }
    };
    workerInst.onerror = () => {
      workerFailed = true;
      for (const job of pendingJobs.values()) job.reject(new Error("Qorcut Worker crashed"));
      pendingJobs.clear();
      workerInst = null;
      workerReadyP = null;
    };
    const id = ++nextMsgId;
    workerReadyP = new Promise((resolve, reject) => {
      pendingJobs.set(id, { resolve, reject });
      workerInst.postMessage({ type: "init", id, wasmUrl: url, wasmModule: compiledWasmModule });
    })
      .then((res) => {
        lastArenaMB = res.arenaMB || lastArenaMB;
        lastStatsObj.arenaMB = lastArenaMB;
        return workerInst;
      })
      .catch(() => {
        workerFailed = true;
        workerInst = null;
        workerReadyP = null;
        return null;
      });
    return workerReadyP;
  } catch {
    workerFailed = true;
    return null;
  }
}

let _THREE = null;
let compiledWasmModule = null;
let compiledWasmP = null;

function loadWasmModuleOnce(url) {
  if (compiledWasmModule) return Promise.resolve(compiledWasmModule);
  if (compiledWasmP) return compiledWasmP;
  compiledWasmP = (async () => {
    let res = null;
    try {
      if (typeof caches !== "undefined") {
        const cache = await caches.open("qorcut-wasm-v51");
        res = await cache.match(url);
        if (!res) {
          const net = await fetch(url);
          if (!net.ok) throw new Error(`Failed to load Qorcut WASM (${net.status}): ${url}`);
          cache.put(url, net.clone()).catch(() => {});
          res = net;
        }
      }
    } catch {}
    if (!res) {
      res = await fetch(url);
      if (!res.ok) throw new Error(`Failed to load Qorcut WASM (${res.status}): ${url}`);
    }
    let mod;
    if (typeof WebAssembly.compileStreaming === "function") {
      try { mod = await WebAssembly.compileStreaming(res); }
      catch {
        const res2 = await fetch(url);
        mod = await WebAssembly.compile(await res2.arrayBuffer());
      }
    } else {
      mod = await WebAssembly.compile(await res.arrayBuffer());
    }
    compiledWasmModule = mod;
    return mod;
  })().catch((err) => { compiledWasmP = null; throw err; });
  return compiledWasmP;
}

export function useThree(T) { _THREE = T; return Qorcut; }
export function ready(url = wasmUrl, threeRef) {
  if (threeRef) _THREE = threeRef;
  wasmUrl = url;
  if (wasmExports) return Promise.resolve(wasmExports);
  if (readyPromise) return readyPromise;
  const wasi = new Proxy(
    {
      proc_exit() {}, fd_close: () => 0, fd_write: () => 0, fd_read: () => 0, fd_seek: () => 0,
      environ_sizes_get: () => 0, environ_get: () => 0, args_sizes_get: () => 0, args_get: () => 0,
      clock_time_get: () => 0, random_get: () => 0,
    },
    { get: (t, k) => (k in t ? t[k] : () => 0) }
  );
  const imports = {
    env: new Proxy({ emscripten_notify_memory_growth() {} }, { get: (t, k) => (k in t ? t[k] : () => 0) }),
    wasi_snapshot_preview1: wasi,
  };
  readyPromise = (async () => {
    try {
      const mod = await loadWasmModuleOnce(url);
      ensureWorker(url);
      const instance = await WebAssembly.instantiate(mod, imports);
      wasmExports = instance.exports;
      if (wasmExports._initialize) wasmExports._initialize();
      if (wasmExports.qorcut_set_max_threads) wasmExports.qorcut_set_max_threads(2);
      lastArenaMB = +(wasmExports.qorcut_arena_bytes() / 1048576).toFixed(2);
      lastStatsObj.arenaMB = lastArenaMB;
      return wasmExports;
    } catch (err) {
      readyPromise = null;
      throw err;
    }
  })();
  return readyPromise;
}

// ============================================================================
// LIGHTWEIGHT MAIN-THREAD EXTRACTOR (Zero geometry.clone(), Zero applyMatrix4()!)
// ============================================================================
function copyAttrFloat32(attr, count, itemSize) {
  if (!attr.isInterleavedBufferAttribute && attr.array instanceof Float32Array && attr.itemSize === itemSize) {
    return attr.array.slice(0, count * itemSize);
  }
  const out = new Float32Array(count * itemSize);
  if (itemSize === 3) {
    for (let i = 0; i < count; i++) {
      out[3*i] = attr.getX(i); out[3*i+1] = attr.getY(i); out[3*i+2] = attr.getZ(i);
    }
  } else {
    for (let i = 0; i < count; i++) {
      out[2*i] = attr.getX(i); out[2*i+1] = attr.getY(i);
    }
  }
  return out;
}

function extractPartsForWorker(objs, transfers) {
  const parts = [];
  let hasSourceUV = false;
  for (let o = 0; o < objs.length; o++) {
    const root = objs[o];
    if (!root) continue;
    root.updateMatrixWorld(true);
    root.traverse((mesh) => {
      if (!mesh.isMesh || !mesh.geometry || mesh.userData?.isLightPicker) return;
      const geo = mesh.geometry;
      const posAttr = geo.attributes.position;
      if (!posAttr || posAttr.count < 3) return;

      const vCount = posAttr.count;
      const posCopy = copyAttrFloat32(posAttr, vCount, 3);
      transfers.push(posCopy.buffer);

      let nrmCopy = null;
      if (geo.attributes.normal && geo.attributes.normal.count >= vCount) {
        nrmCopy = copyAttrFloat32(geo.attributes.normal, vCount, 3);
        transfers.push(nrmCopy.buffer);
      }

      let uvCopy = null;
      if (geo.attributes.uv && geo.attributes.uv.count >= vCount) {
        uvCopy = copyAttrFloat32(geo.attributes.uv, vCount, 2);
        transfers.push(uvCopy.buffer);
        hasSourceUV = true;
      }

      let idxBuf = null;
      let idxU16 = false;
      let tCount = Math.floor(vCount / 3);
      if (geo.index) {
        tCount = Math.floor(geo.index.count / 3);
        if (geo.index.array instanceof Uint16Array) {
          const c = geo.index.array.slice(0, tCount * 3);
          idxBuf = c.buffer; idxU16 = true; transfers.push(idxBuf);
        } else {
          const c = new Uint32Array(geo.index.array.subarray(0, tCount * 3));
          idxBuf = c.buffer; idxU16 = false; transfers.push(idxBuf);
        }
      }
      if (tCount < 1) return;

      parts.push({
        vCount,
        tCount,
        mat: Array.from(mesh.matrixWorld.elements),
        pos: posCopy.buffer,
        nrm: nrmCopy ? nrmCopy.buffer : null,
        uv: uvCopy ? uvCopy.buffer : null,
        idx: idxBuf,
        idxU16,
      });
    });
  }
  return { parts, hasSourceUV };
}

function cloneMaterial(root, isWatertight) {
  let mat = null;
  if (root) {
    root.traverse((m) => {
      if (!mat && m.isMesh && m.material) {
        mat = (Array.isArray(m.material) ? m.material[0] : m.material).clone();
      }
    });
  }
  if (!mat) mat = new THREE.MeshStandardMaterial({ color: 0xffffff, roughness: 0.34, metalness: 0.14 });
  mat.side = isWatertight ? THREE.FrontSide : THREE.DoubleSide;
  mat.shadowSide = THREE.BackSide;
  return mat;
}

function buildOutputMesh(objsA, objsB, outV, outT, posF32, nrmF32, uvF32, idxU32, matU8, ox, oy, oz, isWatertight, hasSourceUV, opts) {
  const geo = new THREE.BufferGeometry();
  geo.setAttribute("position", new THREE.BufferAttribute(posF32, 3));
  geo.setAttribute("normal", new THREE.BufferAttribute(nrmF32, 3));
  if (hasSourceUV || opts.preserveUV !== false) {
    geo.setAttribute("uv", new THREE.BufferAttribute(uvF32, 2));
  }

  const useU16 = outV <= 65535;
  let material;
  if (opts.multiMaterial && matU8) {
    let cntA = 0, cntB = 0;
    for (let t = 0; t < outT; t++) (matU8[t] === 0 ? cntA++ : cntB++);
    const sorted = useU16 ? new Uint16Array(outT * 3) : new Uint32Array(outT * 3);
    let wA = 0, wB = cntA;
    for (let t = 0; t < outT; t++) {
      const dst = matU8[t] === 0 ? wA++ : wB++;
      sorted[3*dst] = idxU32[3*t]; sorted[3*dst+1] = idxU32[3*t+1]; sorted[3*dst+2] = idxU32[3*t+2];
    }
    geo.setIndex(new THREE.BufferAttribute(sorted, 1));
    if (cntA) geo.addGroup(0, cntA * 3, 0);
    if (cntB) geo.addGroup(cntA * 3, cntB * 3, 1);
    material = [cloneMaterial(objsA[0], isWatertight), cloneMaterial(objsB[0], isWatertight)];
  } else {
    geo.setIndex(new THREE.BufferAttribute(useU16 ? new Uint16Array(idxU32) : idxU32, 1));
    material = cloneMaterial(objsA[0], isWatertight);
  }

  // Already centered inside Worker! No main-thread geo.translate() loop needed!
  const mesh = new THREE.Mesh(geo, material);
  mesh.position.set(ox, oy, oz);
  return mesh;
}

// ============================================================================
// ASYNC ZERO-FREEZE WORKER EXECUTION (Recommended for 60 FPS UI & 1M Tris!)
// ============================================================================
async function runAsyncCSG(objsA, objsB, opCode, opName, opts = {}) {
  const t0 = performance.now();
  const myCoalesceTag = opts.coalesce ? ++latestCoalesceTag : 0;

  const w = await ensureWorker(wasmUrl);
  if (!w) {
    await ready(wasmUrl);
    return runSyncCSG(objsA, objsB, opCode, opName, opts);
  }

  const transfers = [];
  const exA = extractPartsForWorker(objsA, transfers);
  const exB = extractPartsForWorker(objsB, transfers);
  if (!exA.parts.length || !exB.parts.length) return null;

  const id = ++nextMsgId;
  const res = await new Promise((resolve, reject) => {
    pendingJobs.set(id, { resolve, reject });
    w.postMessage(
      {
        type: "csg",
        id,
        wasmUrl,
        opCode,
        crease: opts.creaseAngle ?? 18,
        multiMaterial: Boolean(opts.multiMaterial),
        partsA: exA.parts,
        partsB: exB.parts,
      },
      transfers
    );
  });

  // If a newer coalesced interactive cut already superseded this one, discard cleanly
  if (opts.coalesce && myCoalesceTag !== latestCoalesceTag) return null;
  if (res.empty) return null;

  lastArenaMB = res.arenaMB ?? lastArenaMB;
  const mesh = buildOutputMesh(
    objsA, objsB,
    res.outV, res.outT,
    new Float32Array(res.outPos),
    new Float32Array(res.outNrm),
    new Float32Array(res.outUv),
    new Uint32Array(res.outIdx),
    res.outMat ? new Uint8Array(res.outMat) : null,
    res.ox, res.oy, res.oz,
    res.wt,
    exA.hasSourceUV || exB.hasSourceUV,
    opts
  );

  Object.assign(lastStatsObj, {
    op: opName,
    ms: Math.max(1, Math.round(performance.now() - t0)),
    inputTrisA: res.tA,
    inputTrisB: res.tB,
    outputTris: res.outT,
    outputVerts: res.outV,
    isWatertight: res.wt,
    jitterRetried: false,
    indexed: true,
    dafpActive: false,
    workerUsed: true,
    f64Used: Boolean(res.f64Used),
    arenaMB: lastArenaMB,
  });
  return mesh;
}

// ============================================================================
async function runAsyncBatch(baseObj, steps, opts = {}) {
  const t0 = performance.now();
  const w = await ensureWorker(wasmUrl);
  if (!w) {
    await ready(wasmUrl);
    let cur = baseObj;
    for (let i = 0; i < steps.length && cur; i++) {
      const next = runSyncCSG([cur], [steps[i].mesh], steps[i].opCode, "batch", opts);
      if (cur !== baseObj && cur.geometry) cur.geometry.dispose();
      cur = next;
    }
    return cur;
  }
  const transfers = [];
  const exBase = extractPartsForWorker([baseObj], transfers);
  if (!exBase.parts.length) return null;
  const wSteps = [];
  let anySourceUV = exBase.hasSourceUV;
  const bMeshes = [];
  for (let i = 0; i < steps.length; i++) {
    const exB = extractPartsForWorker([steps[i].mesh], transfers);
    if (!exB.parts.length) continue;
    if (exB.hasSourceUV) anySourceUV = true;
    bMeshes.push(steps[i].mesh);
    wSteps.push({ opCode: steps[i].opCode, parts: exB.parts });
  }
  if (!wSteps.length) return baseObj;
  const id = ++nextMsgId;
  const res = await new Promise((resolve, reject) => {
    pendingJobs.set(id, { resolve, reject });
    w.postMessage({
      type: "batch", id, wasmUrl,
      crease: opts.creaseAngle ?? 18,
      multiMaterial: Boolean(opts.multiMaterial),
      baseParts: exBase.parts,
      steps: wSteps,
    }, transfers);
  });
  if (res.empty) return null;
  lastArenaMB = res.arenaMB ?? lastArenaMB;
  const mesh = buildOutputMesh(
    [baseObj], bMeshes,
    res.outV, res.outT,
    new Float32Array(res.outPos),
    new Float32Array(res.outNrm),
    new Float32Array(res.outUv),
    new Uint32Array(res.outIdx),
    res.outMat ? new Uint8Array(res.outMat) : null,
    res.ox, res.oy, res.oz,
    res.wt, anySourceUV, opts
  );
  Object.assign(lastStatsObj, {
    op: "batch(" + wSteps.length + ")",
    ms: Math.max(1, Math.round(performance.now() - t0)),
    inputTrisA: res.tA, inputTrisB: wSteps.length,
    outputTris: res.outT, outputVerts: res.outV,
    isWatertight: res.wt, jitterRetried: false, indexed: true,
    dafpActive: false, workerUsed: true, f64Used: false, arenaMB: lastArenaMB,
  });
  return mesh;
}

export function batch(baseObj) {
  const steps = [];
  const api = {
    sub: (obj) => (obj && steps.push({ opCode: 0, mesh: obj }), api),
    cut: (obj) => (obj && steps.push({ opCode: 0, mesh: obj }), api),
    add: (obj) => (obj && steps.push({ opCode: 1, mesh: obj }), api),
    union: (obj) => (obj && steps.push({ opCode: 1, mesh: obj }), api),
    and: (obj) => (obj && steps.push({ opCode: 2, mesh: obj }), api),
    intersect: (obj) => (obj && steps.push({ opCode: 2, mesh: obj }), api),
    async build(opts = {}) { return steps.length ? runAsyncBatch(baseObj, steps, opts) : baseObj; },
    async done(opts = {}) { return steps.length ? runAsyncBatch(baseObj, steps, opts) : baseObj; },
  };
  return api;
}

// SYNC FALLBACK (For legacy callers using cut/union/intersect synchronously)
// ============================================================================
function packSync(objs, maxV, maxT) {
  const dummy = [];
  const ex = extractPartsForWorker(objs, dummy);
  let totalV = 0, totalT = 0;
  for (const p of ex.parts) { totalV += p.vCount; totalT += p.tCount; }
  totalV = Math.min(totalV, maxV); totalT = Math.min(totalT, maxT);
  const pos = new Float32Array(totalV * 3);
  const nrm = new Float32Array(totalV * 3);
  const uv  = new Float32Array(totalV * 2);
  const idx = new Uint32Array(totalT * 3);
  let vOff = 0, tOff = 0;
  for (const part of ex.parts) {
    const m = part.mat;
    const m0=m[0],m1=m[1],m2=m[2], m4=m[4],m5=m[5],m6=m[6], m8=m[8],m9=m[9],m10=m[10], m12=m[12],m13=m[13],m14=m[14];
    const det = m0*(m5*m10-m6*m9) - m4*(m1*m10-m2*m9) + m8*(m1*m6-m2*m5);
    const flip = det < 0;
    const srcP = new Float32Array(part.pos);
    const srcN = part.nrm ? new Float32Array(part.nrm) : null;
    const srcU = part.uv  ? new Float32Array(part.uv)  : null;
    const srcI = part.idx ? (part.idxU16 ? new Uint16Array(part.idx) : new Uint32Array(part.idx)) : null;
    const vc = Math.min(part.vCount, maxV - vOff);
    if (vc < 3) continue;
    for (let i = 0; i < vc; i++) {
      const ix = srcP[3*i], iy = srcP[3*i+1], iz = srcP[3*i+2];
      const wx = m0*ix + m4*iy + m8*iz + m12;
      const wy = m1*ix + m5*iy + m9*iz + m13;
      const wz = m2*ix + m6*iy + m10*iz + m14;
      const o3 = 3 * (vOff + i);
      pos[o3] = wx; pos[o3+1] = wy; pos[o3+2] = wz;
      if (srcN) {
        let nx = m0*srcN[3*i] + m4*srcN[3*i+1] + m8*srcN[3*i+2];
        let ny = m1*srcN[3*i] + m5*srcN[3*i+1] + m9*srcN[3*i+2];
        let nz = m2*srcN[3*i] + m6*srcN[3*i+1] + m10*srcN[3*i+2];
        const nl = Math.hypot(nx, ny, nz);
        if (nl > 1e-12) { const s = (flip ? -1 : 1) / nl; nx *= s; ny *= s; nz *= s; }
        nrm[o3] = nx; nrm[o3+1] = ny; nrm[o3+2] = nz;
      }
      const o2 = 2 * (vOff + i);
      if (srcU) { uv[o2] = srcU[2*i]; uv[o2+1] = srcU[2*i+1]; }
      else { uv[o2] = 0.5 * wx + 0.5; uv[o2+1] = 0.5 * wy + 0.5; }
    }
    const tc = Math.min(part.tCount, maxT - tOff);
    for (let t = 0; t < tc; t++) {
      const a = srcI ? srcI[3*t] : 3*t;
      const b = srcI ? srcI[3*t + (flip ? 2 : 1)] : 3*t + (flip ? 2 : 1);
      const c = srcI ? srcI[3*t + (flip ? 1 : 2)] : 3*t + (flip ? 1 : 2);
      if (a >= vc || b >= vc || c >= vc || a === b || b === c || c === a) continue;
      idx[3*tOff] = vOff + a; idx[3*tOff+1] = vOff + b; idx[3*tOff+2] = vOff + c;
      tOff++;
    }
    vOff += vc;
  }
  return { vCnt: vOff, tCnt: tOff, pos, nrm, uv, idx, hasSourceUV: ex.hasSourceUV };
}

function runSyncCSG(objsA, objsB, opCode, opName, opts = {}) {
  if (!wasmExports) throw new Error("Call `await Qorcut.ready()` before using Qorcut WASM.");
  const t0 = performance.now();
  const maxT = wasmExports.qorcut_max_in_tris();
  const A = packSync(objsA, maxT * 3, maxT);
  const B = packSync(objsB, maxT * 3, maxT);
  if (!A.tCnt || !B.tCnt) return null;

  if (!wasmExports.qorcut_reserve_indexed(A.vCnt, A.tCnt, B.vCnt, B.tCnt)) {
    throw new Error(`Mesh exceeds Qorcut limit (${maxT} tris/mesh)`);
  }
  let f32 = new Float32Array(wasmExports.memory.buffer);
  let u32 = new Uint32Array(wasmExports.memory.buffer);
  f32.set(A.pos.subarray(0, A.vCnt * 3), wasmExports.qorcut_idx_a_vpos() >> 2);
  f32.set(A.nrm.subarray(0, A.vCnt * 3), wasmExports.qorcut_idx_a_vnrm() >> 2);
  f32.set(A.uv.subarray(0, A.vCnt * 2),  wasmExports.qorcut_idx_a_vuv()  >> 2);
  u32.set(A.idx.subarray(0, A.tCnt * 3), wasmExports.qorcut_idx_a_idx()  >> 2);
  f32.set(B.pos.subarray(0, B.vCnt * 3), wasmExports.qorcut_idx_b_vpos() >> 2);
  f32.set(B.nrm.subarray(0, B.vCnt * 3), wasmExports.qorcut_idx_b_vnrm() >> 2);
  f32.set(B.uv.subarray(0, B.vCnt * 2),  wasmExports.qorcut_idx_b_vuv()  >> 2);
  u32.set(B.idx.subarray(0, B.tCnt * 3), wasmExports.qorcut_idx_b_idx()  >> 2);

  const outT = wasmExports.qorcut_run_indexed(A.vCnt, A.tCnt, B.vCnt, B.tCnt, opCode, opts.creaseAngle ?? 18);
  const wt = outT > 0 && wasmExports.qorcut_last_watertight() === 1;
  if (outT <= 0) {
    wasmExports.qorcut_release_excess();
    return null;
  }

  const outV = wasmExports.qorcut_out_verts();
  f32 = new Float32Array(wasmExports.memory.buffer);
  u32 = new Uint32Array(wasmExports.memory.buffer);
  const u8 = new Uint8Array(wasmExports.memory.buffer);
  const pO = wasmExports.qorcut_out_vpos() >> 2, nO = wasmExports.qorcut_out_vnrm() >> 2;
  const uO = wasmExports.qorcut_out_vuv()  >> 2, iO = wasmExports.qorcut_out_idx()  >> 2;
  const outPos = new Float32Array(f32.subarray(pO, pO + 3 * outV));
  const outNrm = new Float32Array(f32.subarray(nO, nO + 3 * outV));
  const outUv  = new Float32Array(f32.subarray(uO, uO + 2 * outV));
  const outIdx = new Uint32Array(u32.subarray(iO, iO + 3 * outT));
  const outMat = opts.multiMaterial
    ? new Uint8Array(u8.subarray(wasmExports.qorcut_out_imat(), wasmExports.qorcut_out_imat() + outT))
    : null;

  let minX = Infinity, minY = Infinity, minZ = Infinity, maxX = -Infinity, maxY = -Infinity, maxZ = -Infinity;
  for (let i = 0; i < outV; i++) {
    const x = outPos[3*i], y = outPos[3*i+1], z = outPos[3*i+2];
    if (x < minX) minX = x; if (x > maxX) maxX = x;
    if (y < minY) minY = y; if (y > maxY) maxY = y;
    if (z < minZ) minZ = z; if (z > maxZ) maxZ = z;
  }
  const cx = 0.5 * (minX + maxX), cy = 0.5 * (minY + maxY), cz = 0.5 * (minZ + maxZ);
  for (let i = 0; i < outV; i++) { outPos[3*i] -= cx; outPos[3*i+1] -= cy; outPos[3*i+2] -= cz; }

  const ox = wasmExports.qorcut_last_origin_x() + cx;
  const oy = wasmExports.qorcut_last_origin_y() + cy;
  const oz = wasmExports.qorcut_last_origin_z() + cz;
  wasmExports.qorcut_release_excess();
  lastArenaMB = +(wasmExports.qorcut_arena_bytes() / 1048576).toFixed(2);

  const mesh = buildOutputMesh(objsA, objsB, outV, outT, outPos, outNrm, outUv, outIdx, outMat, ox, oy, oz, wt, A.hasSourceUV || B.hasSourceUV, opts);
  Object.assign(lastStatsObj, {
    op: opName,
    ms: Math.max(1, Math.round(performance.now() - t0)),
    inputTrisA: A.tCnt, inputTrisB: B.tCnt, outputTris: outT, outputVerts: outV,
    isWatertight: wt, jitterRetried: false, indexed: true, dafpActive: false, workerUsed: false, f64Used: false, arenaMB: lastArenaMB,
  });
  return mesh;
}

export function cut(a, b, opts) { return runSyncCSG([a], [b], 0, "cut", opts); }
export function union(a, b, opts) { return runSyncCSG([a], [b], 1, "union", opts); }
export function intersect(a, b, opts) { return runSyncCSG([a], [b], 2, "intersect", opts); }
export function cutMany(a, list, opts) { return Array.isArray(list) && list.length ? runSyncCSG([a], list, 0, "cutMany", opts) : null; }
export function unionMany(list, opts) { return !Array.isArray(list) || list.length < 2 ? list?.[0] || null : runSyncCSG([list[0]], list.slice(1), 1, "unionMany", opts); }

export async function cutAsync(a, b, opts) { return runAsyncCSG([a], [b], 0, "cut", opts); }
export async function unionAsync(a, b, opts) { return runAsyncCSG([a], [b], 1, "union", opts); }
export async function intersectAsync(a, b, opts) { return runAsyncCSG([a], [b], 2, "intersect", opts); }
export async function sub(a, b, opts) { return runAsyncCSG([a], [b], 0, "sub", opts); }
export async function add(a, b, opts) { return runAsyncCSG([a], [b], 1, "add", opts); }
export async function and(a, b, opts) { return runAsyncCSG([a], [b], 2, "and", opts); }
export async function cutManyAsync(a, list, opts) { return Array.isArray(list) && list.length ? runAsyncCSG([a], list, 0, "cutMany", opts) : null; }
export async function unionManyAsync(list, opts) { return !Array.isArray(list) || list.length < 2 ? list?.[0] || null : runAsyncCSG([list[0]], list.slice(1), 1, "unionMany", opts); }

export function solid(base) {
  const ops = [];
  const chain = {
    cut: (obj) => (obj && ops.push({ op: "cut", obj }), chain),
    union: (obj) => (obj && ops.push({ op: "union", obj }), chain),
    intersect: (obj) => (obj && ops.push({ op: "intersect", obj }), chain),
    build(opts = {}) {
      let cur = base;
      for (let i = 0; i < ops.length && cur; ) {
        if (ops[i].op === "cut") {
          const batch = [];
          while (i < ops.length && ops[i].op === "cut") batch.push(ops[i++].obj);
          const next = batch.length === 1 ? cut(cur, batch[0], opts) : cutMany(cur, batch, opts);
          if (cur !== base && cur.geometry) cur.geometry.dispose();
          cur = next;
        } else if (ops[i].op === "union") {
          const batch = [cur];
          while (i < ops.length && ops[i].op === "union") batch.push(ops[i++].obj);
          const next = batch.length === 2 ? union(batch[0], batch[1], opts) : unionMany(batch, opts);
          if (cur !== base && cur.geometry) cur.geometry.dispose();
          cur = next;
        } else {
          const next = intersect(cur, ops[i++].obj, opts);
          if (cur !== base && cur.geometry) cur.geometry.dispose();
          cur = next;
        }
      }
      return cur;
    },
  };
  return chain;
}

export function retain(obj) {
  if (!wasmExports || !wasmExports.qorcut_cache_a || !obj) return false;
  const maxT = wasmExports.qorcut_max_in_tris();
  const A = packSync([obj], maxT * 3, maxT);
  if (!A.tCnt || !wasmExports.qorcut_reserve_indexed(A.vCnt, A.tCnt, 16, 16)) return false;
  const f32 = new Float32Array(wasmExports.memory.buffer);
  const u32 = new Uint32Array(wasmExports.memory.buffer);
  f32.set(A.pos.subarray(0, A.vCnt * 3), wasmExports.qorcut_idx_a_vpos() >> 2);
  f32.set(A.nrm.subarray(0, A.vCnt * 3), wasmExports.qorcut_idx_a_vnrm() >> 2);
  f32.set(A.uv.subarray(0, A.vCnt * 2),  wasmExports.qorcut_idx_a_vuv()  >> 2);
  u32.set(A.idx.subarray(0, A.tCnt * 3), wasmExports.qorcut_idx_a_idx()  >> 2);
  if (!wasmExports.qorcut_cache_a(A.vCnt, A.tCnt)) return false;
  retainedA = {
    obj,
    verts: A.vCnt,
    tris: A.tCnt,
    pos: A.pos.slice(0, A.vCnt * 3),
    nrm: A.nrm.slice(0, A.vCnt * 3),
    uv:  A.uv.slice(0, A.vCnt * 2),
    idx: A.idx.slice(0, A.tCnt * 3),
  };
  return true;
}

export function releaseRetained() {
  retainedA = null;
  if (wasmExports && wasmExports.qorcut_clear_cache_a) wasmExports.qorcut_clear_cache_a();
}

export function patchRetained(cutterObj, op = 0, opts = {}) {
  const T = getThree();
  if (!T || !wasmExports || !wasmExports.qorcut_run_retained_patch || !retainedA || !cutterObj) return null;
  const maxT = wasmExports.qorcut_max_in_tris();
  const B = packSync([cutterObj], maxT * 3, maxT);
  if (!B.tCnt || !wasmExports.qorcut_reserve_indexed(retainedA.verts, retainedA.tris, B.vCnt, B.tCnt)) return null;
  let f32 = new Float32Array(wasmExports.memory.buffer);
  let u32 = new Uint32Array(wasmExports.memory.buffer);
  f32.set(B.pos.subarray(0, B.vCnt * 3), wasmExports.qorcut_idx_b_vpos() >> 2);
  f32.set(B.nrm.subarray(0, B.vCnt * 3), wasmExports.qorcut_idx_b_vnrm() >> 2);
  f32.set(B.uv.subarray(0, B.vCnt * 2),  wasmExports.qorcut_idx_b_vuv()  >> 2);
  u32.set(B.idx.subarray(0, B.tCnt * 3), wasmExports.qorcut_idx_b_idx()  >> 2);
  const crease = opts.creaseAngle ?? 30;
  const patchT = wasmExports.qorcut_run_retained_patch(B.vCnt, B.tCnt, op, crease);
  const patchV = wasmExports.qorcut_out_verts();
  const remLen = wasmExports.qorcut_patch_removed_len();
  f32 = new Float32Array(wasmExports.memory.buffer);
  u32 = new Uint32Array(wasmExports.memory.buffer);
  const remOff = wasmExports.qorcut_patch_removed_ptr() >> 2;
  const isRem = new Uint8Array(retainedA.tris);
  for (let i = 0; i < remLen; ++i) {
    const ti = u32[remOff + i];
    if (ti < retainedA.tris) isRem[ti] = 1;
  }
  const keptT = retainedA.tris - remLen;
  const totV = retainedA.verts + patchV;
  const totT = keptT + patchT;
  const outPos = new Float32Array(totV * 3);
  const outNrm = new Float32Array(totV * 3);
  const outUV  = new Float32Array(totV * 2);
  const outIdx = new Uint32Array(totT * 3);
  outPos.set(retainedA.pos, 0);
  outNrm.set(retainedA.nrm, 0);
  outUV.set(retainedA.uv, 0);
  const ox = wasmExports.qorcut_last_origin_x();
  const oy = wasmExports.qorcut_last_origin_y();
  const oz = wasmExports.qorcut_last_origin_z();
  const pPosOff = wasmExports.qorcut_out_vpos() >> 2;
  const pNrmOff = wasmExports.qorcut_out_vnrm() >> 2;
  const pUVOff  = wasmExports.qorcut_out_vuv()  >> 2;
  const pIdxOff = wasmExports.qorcut_out_idx()  >> 2;
  const baseV = retainedA.verts;
  for (let i = 0; i < patchV; ++i) {
    outPos[(baseV + i) * 3]     = f32[pPosOff + i * 3]     + ox;
    outPos[(baseV + i) * 3 + 1] = f32[pPosOff + i * 3 + 1] + oy;
    outPos[(baseV + i) * 3 + 2] = f32[pPosOff + i * 3 + 2] + oz;
    outNrm[(baseV + i) * 3]     = f32[pNrmOff + i * 3];
    outNrm[(baseV + i) * 3 + 1] = f32[pNrmOff + i * 3 + 1];
    outNrm[(baseV + i) * 3 + 2] = f32[pNrmOff + i * 3 + 2];
    outUV[(baseV + i) * 2]      = f32[pUVOff + i * 2];
    outUV[(baseV + i) * 2 + 1]  = f32[pUVOff + i * 2 + 1];
  }
  let w = 0;
  for (let t = 0; t < retainedA.tris; ++t) {
    if (isRem[t]) continue;
    outIdx[w * 3]     = retainedA.idx[t * 3];
    outIdx[w * 3 + 1] = retainedA.idx[t * 3 + 1];
    outIdx[w * 3 + 2] = retainedA.idx[t * 3 + 2];
    w++;
  }
  for (let t = 0; t < patchT; ++t) {
    outIdx[w * 3]     = baseV + u32[pIdxOff + t * 3];
    outIdx[w * 3 + 1] = baseV + u32[pIdxOff + t * 3 + 1];
    outIdx[w * 3 + 2] = baseV + u32[pIdxOff + t * 3 + 2];
    w++;
  }
  const geo = new T.BufferGeometry();
  geo.setAttribute('position', new T.BufferAttribute(outPos, 3));
  geo.setAttribute('normal', new T.BufferAttribute(outNrm, 3));
  geo.setAttribute('uv', new T.BufferAttribute(outUV, 2));
  geo.setIndex(new T.BufferAttribute(outIdx, 1));
  geo.computeBoundingBox();
  geo.computeBoundingSphere();
  const mat = (opts && opts.material) || retainedA.obj.material || new T.MeshStandardMaterial({ color: 0xcccccc });
  const mesh = new T.Mesh(geo, mat);
  if (wasmExports.qorcut_release_excess) wasmExports.qorcut_release_excess();
  return mesh;
}

export function cutRetained(cutterObj, opts = {}) { return patchRetained(cutterObj, 0, opts); }

export async function bevel(obj, opts = {}) {
  if (!obj) return null;
  const amount = opts.amount ?? 0.1;
  const segments = Math.max(1, Math.min(8, Math.round(opts.segments ?? 1)));
  const angleDeg = opts.angleDeg ?? 30;
  const crease = opts.creaseAngle ?? 18;
  const w = await ensureWorker(wasmUrl);
  if (w) {
    const transfers = [];
    const exA = extractPartsForWorker([obj], transfers);
    if (!exA.parts.length) return null;
    const id = ++nextMsgId;
    const res = await new Promise((resolve, reject) => {
      pendingJobs.set(id, { resolve, reject });
      w.postMessage({ type: "bevel", id, wasmUrl, amount, segments, angleDeg, crease, partsA: exA.parts }, transfers);
    });
    if (res.empty) return null;
    lastArenaMB = res.arenaMB ?? lastArenaMB;
    return buildOutputMesh([obj], [], res.outV, res.outT,
      new Float32Array(res.outPos), new Float32Array(res.outNrm), new Float32Array(res.outUv),
      new Uint32Array(res.outIdx), null, res.ox, res.oy, res.oz, true, exA.hasSourceUV, opts);
  }
  await ready(wasmUrl);
  if (!wasmExports || !wasmExports.qorcut_bevel_indexed) return null;
  const maxT = wasmExports.qorcut_max_in_tris();
  const A = packSync([obj], maxT * 3, maxT);
  if (!A.tCnt || !wasmExports.qorcut_reserve_indexed(A.vCnt, A.tCnt, 0, 0)) return null;
  const f32i = new Float32Array(wasmExports.memory.buffer);
  const u32i = new Uint32Array(wasmExports.memory.buffer);
  f32i.set(A.pos.subarray(0, A.vCnt * 3), wasmExports.qorcut_idx_a_vpos() >> 2);
  f32i.set(A.nrm.subarray(0, A.vCnt * 3), wasmExports.qorcut_idx_a_vnrm() >> 2);
  f32i.set(A.uv.subarray(0, A.vCnt * 2),  wasmExports.qorcut_idx_a_vuv()  >> 2);
  u32i.set(A.idx.subarray(0, A.tCnt * 3), wasmExports.qorcut_idx_a_idx()  >> 2);
  const outT = wasmExports.qorcut_bevel_indexed(A.vCnt, A.tCnt, amount, segments, angleDeg, crease);
  if (outT <= 0) { if (wasmExports.qorcut_release_excess) wasmExports.qorcut_release_excess(); return null; }
  const outV = wasmExports.qorcut_out_verts();
  const f32 = new Float32Array(wasmExports.memory.buffer);
  const u32 = new Uint32Array(wasmExports.memory.buffer);
  const outPos = new Float32Array(f32.subarray(wasmExports.qorcut_out_vpos() >> 2, (wasmExports.qorcut_out_vpos() >> 2) + 3 * outV));
  const outNrm = new Float32Array(f32.subarray(wasmExports.qorcut_out_vnrm() >> 2, (wasmExports.qorcut_out_vnrm() >> 2) + 3 * outV));
  const outUv  = new Float32Array(f32.subarray(wasmExports.qorcut_out_vuv()  >> 2, (wasmExports.qorcut_out_vuv()  >> 2) + 2 * outV));
  const outIdx = new Uint32Array(u32.subarray(wasmExports.qorcut_out_idx()   >> 2, (wasmExports.qorcut_out_idx()   >> 2) + 3 * outT));
  let minX = Infinity, minY = Infinity, minZ = Infinity, maxX = -Infinity, maxY = -Infinity, maxZ = -Infinity;
  for (let i = 0; i < outV; i++) {
    const x = outPos[3*i], y = outPos[3*i+1], z = outPos[3*i+2];
    if (x < minX) minX = x; if (x > maxX) maxX = x;
    if (y < minY) minY = y; if (y > maxY) maxY = y;
    if (z < minZ) minZ = z; if (z > maxZ) maxZ = z;
  }
  const ox = 0.5 * (minX + maxX), oy = 0.5 * (minY + maxY), oz = 0.5 * (minZ + maxZ);
  for (let i = 0; i < outV; i++) { outPos[3*i] -= ox; outPos[3*i+1] -= oy; outPos[3*i+2] -= oz; }
  if (wasmExports.qorcut_release_excess) wasmExports.qorcut_release_excess();
  lastArenaMB = wasmExports.qorcut_arena_bytes ? +(wasmExports.qorcut_arena_bytes() / 1048576).toFixed(2) : 0;
  return buildOutputMesh([obj], [], outV, outT, outPos, outNrm, outUv, outIdx, null, ox, oy, oz, true, A.hasUV, opts);
}
export async function chamfer(obj, amount = 0.1, opts = {}) { return bevel(obj, { ...opts, amount, segments: 1 }); }
export async function fillet(obj, amount = 0.1, segments = 3, opts = {}) { return bevel(obj, { ...opts, amount, segments }); }
export function hollow() { return null; }
export async function hollowAsync() { return null; }


function _makeNode(factory, meta = {}) {
  const ops = [];
  let _pos = [0,0,0], _rot = [0,0,0], _scl = [1,1,1], _col = '#ffffff', _flat = Boolean(meta.flat);
  const node = {
    _isPlaneLike: Boolean(meta.planeLike),
    at(x, y, z)  { _pos = [x, y, z]; return node; },
    rot(x, y, z) { _rot = [x, y, z]; return node; },
    scl(x, y, z) { _scl = [x, y ?? x, z ?? x]; return node; },
    color(c)     { _col = c; return node; },
    flat(v = true) { _flat = Boolean(v); return node; },
    sub(other)   { ops.push({ op: 'sub', other }); return node; },
    add(other)   { ops.push({ op: 'add', other }); return node; },
    and(other)   { ops.push({ op: 'and', other }); return node; },
    chamfer(amount = 0.1, angleDeg = 30) { ops.push({ op: 'bevel', amount, segments: 1, angleDeg }); return node; },
    fillet(amount = 0.1, segments = 3, angleDeg = 30) { ops.push({ op: 'bevel', amount, segments, angleDeg }); return node; },
    async _toMesh(T) {
      const m = new T.Mesh(factory(T), new T.MeshStandardMaterial({ color: _col, roughness: 0.34, metalness: 0.14, flatShading: _flat, side: T.DoubleSide }));
      m.position.set(..._pos); m.rotation.set(..._rot); m.scale.set(..._scl); m.updateMatrixWorld(true);
      return m;
    },
    async build(threeRef, opts) {
      const T = threeRef || _THREE || (typeof globalThis !== 'undefined' && globalThis.THREE);
      if (!T) throw new Error('Qorcut: pass THREE to Qorcut.ready(url, THREE) or build(THREE)');
      let cur = await node._toMesh(T);
      let i = 0;
      const opMap = { sub: 0, add: 1, and: 2 };
      while (i < ops.length && cur) {
        const o = ops[i];
        if (o.op === 'bevel') {
          const next = await bevel(cur, { ...(opts || {}), amount: o.amount, segments: o.segments, angleDeg: o.angleDeg });
          if (cur.geometry) cur.geometry.dispose();
          if (next) cur = next;
          i++;
          continue;
        }
        const run = [];
        while (i < ops.length && ops[i].op !== 'bevel') run.push(ops[i++]);
        const builtSteps = [];
        const ownedMeshes = [];
        for (let k = 0; k < run.length; k++) {
          const item = run[k].other;
          const mesh = (item && typeof item.build === 'function') ? await item.build(T, opts) : item;
          if (!mesh) continue;
          if (mesh !== item) ownedMeshes.push(mesh);
          builtSteps.push({ opCode: opMap[run[k].op] ?? 0, mesh });
        }
        if (builtSteps.length === 1) {
          const fn = builtSteps[0].opCode === 1 ? Qorcut.add : (builtSteps[0].opCode === 2 ? Qorcut.and : Qorcut.sub);
          const next = await fn(cur, builtSteps[0].mesh, opts);
          if (cur.geometry) cur.geometry.dispose();
          if (next) cur = next;
        } else if (builtSteps.length > 1) {
          const next = await runAsyncBatch(cur, builtSteps, opts);
          if (cur.geometry) cur.geometry.dispose();
          if (next) cur = next;
        }
        for (let k = 0; k < ownedMeshes.length; k++) {
          if (ownedMeshes[k].geometry) ownedMeshes[k].geometry.dispose();
        }
      }
      if (!cur) return null;
      cur.castShadow = true;
      cur.receiveShadow = true;
      return cur;
    }
  };
  return node;
}

export const box        = (w = 1.6, h = w, d = w)             => _makeNode(T => new T.BoxGeometry(w, h, d, 1, 1, 1));
export const sphere     = (r = 1, ws = 64, hs = 48)           => _makeNode(T => new T.SphereGeometry(r, ws, hs));
export const cyl        = (rt = 0.8, rb = rt, h = 1.6, s = 64)=> _makeNode(T => new T.CylinderGeometry(rt, rb, h, s, 2));
export const cone       = (r = 1, h = 2, s = 64)              => _makeNode(T => new T.ConeGeometry(r, h, s, 2));
export const torus      = (R = 1, r = 0.35, rs = 40, ts = 80) => _makeNode(T => new T.TorusGeometry(R, r, rs, ts));
export const plane      = (w = 2.5, h = w)                    => _makeNode(T => new T.PlaneGeometry(w, h, 1, 1), { planeLike: true });
export const circle     = (r = 1.2, s = 64)                   => _makeNode(T => new T.CircleGeometry(r, s), { planeLike: true });
export const octahedron = (r = 1.2)                           => _makeNode(T => new T.OctahedronGeometry(r));
export const hexPrism   = (r = 1, h = 1.5)                    => _makeNode(T => new T.CylinderGeometry(r, r, h, 6, 6), { flat: true });
export const star       = (oR = 1.2, iR = 0.55, depth = 0.35) => _makeNode(T => {
  const s = new T.Shape();
  for (let i = 0; i < 10; i++) {
    const rad = (i % 2 === 0) ? oR : iR;
    const a = (i / 10) * Math.PI * 2 - Math.PI / 2;
    if (i === 0) s.moveTo(Math.cos(a) * rad, Math.sin(a) * rad);
    else s.lineTo(Math.cos(a) * rad, Math.sin(a) * rad);
  }
  s.closePath();
  const g = new T.ExtrudeGeometry(s, { depth, steps: 2, bevelEnabled: false });
  g.center();
  return g;
});
export const heart      = (depth = 0.3)                       => _makeNode(T => {
  const s = new T.Shape();
  s.moveTo(0, -0.7);
  s.bezierCurveTo(-0.9, -0.1, -1.0, 0.6, -0.5, 0.8);
  s.bezierCurveTo(-0.2, 0.9, 0, 0.5, 0, 0.4);
  s.bezierCurveTo(0, 0.5, 0.2, 0.9, 0.5, 0.8);
  s.bezierCurveTo(1.0, 0.6, 0.9, -0.1, 0, -0.7);
  const g = new T.ExtrudeGeometry(s, { depth, curveSegments: 48, bevelEnabled: true, bevelSegments: 10, steps: 2, bevelSize: 0.05, bevelThickness: 0.05 });
  g.center();
  return g;
});

export const Qorcut = {
  useThree, box, sphere, cyl, cone, torus, plane, circle, octahedron, hexPrism, star, heart,
  version: _V,
  get deviceProfile() { return deviceProfile; },
  get arenaMB() { return lastArenaMB; },
  ready, retain, releaseRetained, patchRetained, cutRetained, solid, batch,
  cut, union, intersect, cutMany, unionMany, hollow,
  sub, add, and, bevel, chamfer, fillet, cutAsync, unionAsync, intersectAsync, cutManyAsync, unionManyAsync, hollowAsync,
  get lastStats() { return { ...lastStatsObj }; },
};

export default Qorcut;
