#include <cstdint>
#include <cstddef>
#include <cmath>
#include <cstring>
#include <algorithm>
#include <numeric>
#include <vector>
#include <deque>
#include <unordered_map>

#ifdef __wasm_simd128__
#include <wasm_simd128.h>
#endif

#if defined(__EMSCRIPTEN__)
#include <emscripten/emscripten.h>
#define QORCUT_EXPORT extern "C" EMSCRIPTEN_KEEPALIVE
#elif defined(__wasm__)
#define QORCUT_EXPORT extern "C" __attribute__((visibility("default")))
#else
#define QORCUT_EXPORT extern "C"
#endif

namespace qorcut_apex {

static constexpr double SPLIT_CONST = 134217729.0;

struct Exp {
    static constexpr int MAX_LEN = 256;
    double d[MAX_LEN];
    int len = 0;

    inline void set(double v) {
        if (v == 0.0) { len = 0; }
        else { d[0] = v; len = 1; }
    }
    inline int sign() const {
        for (int i = len - 1; i >= 0; --i) {
            if (d[i] > 0.0) return 1;
            if (d[i] < 0.0) return -1;
        }
        return 0;
    }
    inline double estimate() const {
        double s = 0.0;
        for (int i = 0; i < len; ++i) s += d[i];
        return s;
    }
    inline void negate() {
        for (int i = 0; i < len; ++i) d[i] = -d[i];
    }
};

static inline void twoSum(double a, double b, double& x, double& y) {
    x = a + b;
    double bv = x - a;
    double av = x - bv;
    double br = b - bv;
    double ar = a - av;
    y = ar + br;
}

static inline void twoDiff(double a, double b, double& x, double& y) {
    x = a - b;
    double bv = a - x;
    double av = x + bv;
    double br = bv - b;
    double ar = a - av;
    y = ar + br;
}

static inline void splitDouble(double a, double& ahi, double& alo) {
    double c = SPLIT_CONST * a;
    double abig = c - a;
    ahi = c - abig;
    alo = a - ahi;
}

static inline void twoProd(double a, double b, double& x, double& y) {
    x = a * b;
    double ahi, alo, bhi, blo;
    splitDouble(a, ahi, alo);
    splitDouble(b, bhi, blo);
    double err1 = x - (ahi * bhi);
    double err2 = err1 - (alo * bhi);
    double err3 = err2 - (ahi * blo);
    y = (alo * blo) - err3;
}

static inline int compressExp(int elen, const double* e, double* h) {
    if (elen == 0) return 0;
    double q = e[elen - 1];
    int bottom = elen - 1;
    double tmp[Exp::MAX_LEN];
    for (int i = elen - 2; i >= 0; --i) {
        double enow = e[i];
        double qnew, hh;
        twoSum(q, enow, qnew, hh);
        if (hh != 0.0) {
            tmp[bottom--] = qnew;
            q = hh;
        } else {
            q = qnew;
        }
    }
    tmp[bottom] = q;
    int top = 0;
    for (int i = bottom + 1; i < elen; ++i) {
        double enow = tmp[i];
        double qnew, hh;
        twoSum(enow, q, qnew, hh);
        if (hh != 0.0) h[top++] = hh;
        q = qnew;
    }
    if (q != 0.0 || top == 0) {
        if (q != 0.0) h[top++] = q;
    }
    return top;
}

static inline int expSumRaw(int elen, const double* e, int flen, const double* f, double* h) {
    if (elen == 0) {
        for (int i = 0; i < flen; ++i) h[i] = f[i];
        return flen;
    }
    if (flen == 0) {
        for (int i = 0; i < elen; ++i) h[i] = e[i];
        return elen;
    }
    int eidx = 0, fidx = 0, hidx = 0;
    double enow = e[0], fnow = f[0];
    double q;
    if ((fnow > enow) == (fnow > -enow)) {
        q = enow; eidx++;
        if (eidx < elen) enow = e[eidx];
    } else {
        q = fnow; fidx++;
        if (fidx < flen) fnow = f[fidx];
    }
    double hh, qnew;
    if (eidx < elen && fidx < flen) {
        if ((fnow > enow) == (fnow > -enow)) {
            twoSum(enow, q, qnew, hh);
            eidx++; if (eidx < elen) enow = e[eidx];
        } else {
            twoSum(fnow, q, qnew, hh);
            fidx++; if (fidx < flen) fnow = f[fidx];
        }
        q = qnew;
        if (hh != 0.0) h[hidx++] = hh;
        while (eidx < elen && fidx < flen) {
            if ((fnow > enow) == (fnow > -enow)) {
                twoSum(q, enow, qnew, hh);
                eidx++; if (eidx < elen) enow = e[eidx];
            } else {
                twoSum(q, fnow, qnew, hh);
                fidx++; if (fidx < flen) fnow = f[fidx];
            }
            q = qnew;
            if (hh != 0.0) h[hidx++] = hh;
        }
    }
    while (eidx < elen) {
        twoSum(q, enow, qnew, hh);
        eidx++; if (eidx < elen) enow = e[eidx];
        q = qnew;
        if (hh != 0.0) h[hidx++] = hh;
    }
    while (fidx < flen) {
        twoSum(q, fnow, qnew, hh);
        fidx++; if (fidx < flen) fnow = f[fidx];
        q = qnew;
        if (hh != 0.0) h[hidx++] = hh;
    }
    if (q != 0.0) h[hidx++] = q;
    return hidx;
}

static inline int expScaleRaw(int elen, const double* e, double b, double* h) {
    if (elen == 0 || b == 0.0) return 0;
    double bhi, blo;
    splitDouble(b, bhi, blo);
    double q, hh;
    twoProd(e[0], b, q, hh);
    int hidx = 0;
    if (hh != 0.0) h[hidx++] = hh;
    for (int i = 1; i < elen; ++i) {
        double enow = e[i];
        double prod1, prod0;
        twoProd(enow, b, prod1, prod0);
        double sum, t1, t2;
        twoSum(q, prod0, sum, hh);
        if (hh != 0.0) h[hidx++] = hh;
        twoSum(prod1, sum, q, t1);
        if (t1 != 0.0) h[hidx++] = t1;
        (void)t2;
    }
    if (q != 0.0) h[hidx++] = q;
    return hidx;
}

static inline Exp expAdd(const Exp& a, const Exp& b) {
    Exp r;
    if (a.len + b.len <= Exp::MAX_LEN) {
        r.len = expSumRaw(a.len, a.d, b.len, b.d, r.d);
        if (r.len > 64) {
            double c[Exp::MAX_LEN];
            int cl = compressExp(r.len, r.d, c);
            std::memcpy(r.d, c, (size_t)cl * sizeof(double));
            r.len = cl;
        }
    } else {
        double ca[Exp::MAX_LEN], cb[Exp::MAX_LEN], tmp[Exp::MAX_LEN * 2];
        int la = compressExp(a.len, a.d, ca);
        int lb = compressExp(b.len, b.d, cb);
        int lt = expSumRaw(la, ca, lb, cb, tmp);
        r.len = compressExp(lt, tmp, r.d);
    }
    return r;
}

static inline Exp expSub(const Exp& a, const Exp& b) {
    Exp nb = b;
    nb.negate();
    return expAdd(a, nb);
}

static inline Exp expScale(const Exp& a, double s) {
    Exp r;
    if (a.len == 0 || s == 0.0) { r.len = 0; return r; }
    if (a.len * 2 <= Exp::MAX_LEN) {
        r.len = expScaleRaw(a.len, a.d, s, r.d);
        if (r.len > 64) {
            double c[Exp::MAX_LEN];
            int cl = compressExp(r.len, r.d, c);
            std::memcpy(r.d, c, (size_t)cl * sizeof(double));
            r.len = cl;
        }
    } else {
        double ca[Exp::MAX_LEN], tmp[Exp::MAX_LEN * 2];
        int la = compressExp(a.len, a.d, ca);
        int lt = expScaleRaw(la, ca, s, tmp);
        r.len = compressExp(lt, tmp, r.d);
    }
    return r;
}

static inline Exp expMul(const Exp& a, const Exp& b) {
    Exp acc; acc.len = 0;
    if (a.len == 0 || b.len == 0) return acc;
    const Exp* p = (a.len >= b.len) ? &a : &b;
    const Exp* q = (a.len >= b.len) ? &b : &a;
    for (int i = 0; i < q->len; ++i) {
        if (q->d[i] == 0.0) continue;
        Exp term = expScale(*p, q->d[i]);
        acc = expAdd(acc, term);
    }
    if (acc.len > 32) {
        double c[Exp::MAX_LEN];
        int cl = compressExp(acc.len, acc.d, c);
        std::memcpy(acc.d, c, (size_t)cl * sizeof(double));
        acc.len = cl;
    }
    return acc;
}

static inline Exp expDiff2(double a, double b) {
    Exp r;
    double x, y;
    twoDiff(a, b, x, y);
    r.len = 0;
    if (y != 0.0) r.d[r.len++] = y;
    if (x != 0.0) r.d[r.len++] = x;
    return r;
}

static inline Exp expProd2(double a, double b) {
    Exp r;
    double x, y;
    twoProd(a, b, x, y);
    r.len = 0;
    if (y != 0.0) r.d[r.len++] = y;
    if (x != 0.0) r.d[r.len++] = x;
    return r;
}

static inline Exp det2x2Exact(double a, double b, double c, double d) {
    Exp p1 = expProd2(a, d);
    Exp p2 = expProd2(b, c);
    return expSub(p1, p2);
}

static inline Exp orient2dExp(const double pa[2], const double pb[2], const double pc[2]) {
    Exp ax = expDiff2(pa[0], pc[0]);
    Exp ay = expDiff2(pa[1], pc[1]);
    Exp bx = expDiff2(pb[0], pc[0]);
    Exp by = expDiff2(pb[1], pc[1]);
    return expSub(expMul(ax, by), expMul(ay, bx));
}

static inline int orient2d(const double pa[2], const double pb[2], const double pc[2]) {
    double dl = (pa[0] - pc[0]) * (pb[1] - pc[1]);
    double dr = (pa[1] - pc[1]) * (pb[0] - pc[0]);
    double det = dl - dr;
    double detsum;
    if (dl > 0.0) {
        if (dr <= 0.0) return det > 0.0 ? 1 : (det < 0.0 ? -1 : 0);
        detsum = dl + dr;
    } else if (dl < 0.0) {
        if (dr >= 0.0) return det > 0.0 ? 1 : (det < 0.0 ? -1 : 0);
        detsum = -dl - dr;
    } else {
        return det > 0.0 ? 1 : (det < 0.0 ? -1 : 0);
    }
    double err = 3.3306690738754716e-16 * detsum;
    if (det > err) return 1;
    if (det < -err) return -1;
    return orient2dExp(pa, pb, pc).sign();
}

static inline Exp orient3dExp(const double pa[3], const double pb[3], const double pc[3], const double pd[3]) {
    Exp adx = expDiff2(pa[0], pd[0]);
    Exp ady = expDiff2(pa[1], pd[1]);
    Exp adz = expDiff2(pa[2], pd[2]);
    Exp bdx = expDiff2(pb[0], pd[0]);
    Exp bdy = expDiff2(pb[1], pd[1]);
    Exp bdz = expDiff2(pb[2], pd[2]);
    Exp cdx = expDiff2(pc[0], pd[0]);
    Exp cdy = expDiff2(pc[1], pd[1]);
    Exp cdz = expDiff2(pc[2], pd[2]);
    Exp bc = expSub(expMul(bdx, cdy), expMul(cdx, bdy));
    Exp ca = expSub(expMul(cdx, ady), expMul(adx, cdy));
    Exp ab = expSub(expMul(adx, bdy), expMul(bdx, ady));
    return expAdd(expAdd(expMul(adz, bc), expMul(bdz, ca)), expMul(cdz, ab));
}

static inline int orient3d(const double pa[3], const double pb[3], const double pc[3], const double pd[3]) {
    double adx = pa[0] - pd[0], bdx = pb[0] - pd[0], cdx = pc[0] - pd[0];
    double ady = pa[1] - pd[1], bdy = pb[1] - pd[1], cdy = pc[1] - pd[1];
    double adz = pa[2] - pd[2], bdz = pb[2] - pd[2], cdz = pc[2] - pd[2];
    double bdxcdy = bdx * cdy, cdxbdy = cdx * bdy;
    double cdxady = cdx * ady, adxcdy = adx * cdy;
    double adxbdy = adx * bdy, bdxady = bdx * ady;
    double det = adz * (bdxcdy - cdxbdy) + bdz * (cdxady - adxcdy) + cdz * (adxbdy - bdxady);
    double permanent = (std::fabs(bdxcdy) + std::fabs(cdxbdy)) * std::fabs(adz)
                     + (std::fabs(cdxady) + std::fabs(adxcdy)) * std::fabs(bdz)
                     + (std::fabs(adxbdy) + std::fabs(bdxady)) * std::fabs(cdz);
    double err = 7.7715611723761027e-16 * permanent;
    if (det > err) return 1;
    if (det < -err) return -1;
    return orient3dExp(pa, pb, pc, pd).sign();
}

static inline Exp incircleExp(const double pa[2], const double pb[2], const double pc[2], const double pd[2]) {
    Exp adx = expDiff2(pa[0], pd[0]);
    Exp ady = expDiff2(pa[1], pd[1]);
    Exp bdx = expDiff2(pb[0], pd[0]);
    Exp bdy = expDiff2(pb[1], pd[1]);
    Exp cdx = expDiff2(pc[0], pd[0]);
    Exp cdy = expDiff2(pc[1], pd[1]);
    Exp alift = expAdd(expMul(adx, adx), expMul(ady, ady));
    Exp blift = expAdd(expMul(bdx, bdx), expMul(bdy, bdy));
    Exp clift = expAdd(expMul(cdx, cdx), expMul(cdy, cdy));
    Exp bc = expSub(expMul(bdx, cdy), expMul(cdx, bdy));
    Exp ca = expSub(expMul(cdx, ady), expMul(adx, cdy));
    Exp ab = expSub(expMul(adx, bdy), expMul(bdx, ady));
    return expAdd(expAdd(expMul(alift, bc), expMul(blift, ca)), expMul(clift, ab));
}

static inline int incircle(const double pa[2], const double pb[2], const double pc[2], const double pd[2]) {
    double adx = pa[0] - pd[0], ady = pa[1] - pd[1];
    double bdx = pb[0] - pd[0], bdy = pb[1] - pd[1];
    double cdx = pc[0] - pd[0], cdy = pc[1] - pd[1];
    double bdxcdy = bdx * cdy, cdxbdy = cdx * bdy;
    double cdxady = cdx * ady, adxcdy = adx * cdy;
    double adxbdy = adx * bdy, bdxady = bdx * ady;
    double alift = adx * adx + ady * ady;
    double blift = bdx * bdx + bdy * bdy;
    double clift = cdx * cdx + cdy * cdy;
    double det = alift * (bdxcdy - cdxbdy) + blift * (cdxady - adxcdy) + clift * (adxbdy - bdxady);
    double permanent = (std::fabs(bdxcdy) + std::fabs(cdxbdy)) * alift
                     + (std::fabs(cdxady) + std::fabs(adxcdy)) * blift
                     + (std::fabs(adxbdy) + std::fabs(bdxady)) * clift;
    double err = 1.1102230246251565e-15 * permanent;
    if (det > err) return 1;
    if (det < -err) return -1;
    return incircleExp(pa, pb, pc, pd).sign();
}

struct ExactExp4 {
    Exp hx, hy, hz, hw;
    inline const Exp& hCoord(int axis) const { return axis == 0 ? hx : (axis == 1 ? hy : hz); }
};

struct ExactPt {
    enum Kind : uint8_t { EXPLICIT = 0, LPI = 1, TPI = 2 };
    double x = 0.0, y = 0.0, z = 0.0;
    double err = 0.0;
    uint32_t refs[9] = {0};
    int32_t expIdx = -1;
    Kind kind = EXPLICIT;

    static ExactPt fromExplicit(double px, double py, double pz) {
        ExactPt pt;
        pt.kind = EXPLICIT;
        pt.x = px; pt.y = py; pt.z = pz;
        pt.err = 0.0;
        pt.expIdx = -1;
        return pt;
    }

    inline double coord(int axis) const {
        return axis == 0 ? x : (axis == 1 ? y : z);
    }
};

struct ExactPool {
    std::vector<ExactPt> pts;
    std::deque<ExactExp4> exps;

    void clear() {
        std::vector<ExactPt>().swap(pts);
        std::deque<ExactExp4>().swap(exps);
    }
    inline size_t size() const { return pts.size(); }
    inline ExactPt& operator[](size_t i) { return pts[i]; }
    inline const ExactPt& operator[](size_t i) const { return pts[i]; }
    inline uint32_t push(const ExactPt& p) { uint32_t id = (uint32_t)pts.size(); pts.push_back(p); return id; }
    inline void pop() { pts.pop_back(); }

    const ExactExp4& ensureExp(uint32_t id) {
        if (pts[id].expIdx >= 0) return exps[(size_t)pts[id].expIdx];
        ExactExp4 e;
        const ExactPt& pt = pts[id];
        if (pt.kind == ExactPt::EXPLICIT) {
            e.hx.set(pt.x); e.hy.set(pt.y); e.hz.set(pt.z); e.hw.set(1.0);
        } else if (pt.kind == ExactPt::LPI) {
            const ExactPt& P = pts[pt.refs[0]]; const ExactPt& Q = pts[pt.refs[1]];
            const ExactPt& R = pts[pt.refs[2]]; const ExactPt& S = pts[pt.refs[3]]; const ExactPt& T = pts[pt.refs[4]];
            double p[3] = {P.x, P.y, P.z}, q[3] = {Q.x, Q.y, Q.z};
            double r[3] = {R.x, R.y, R.z}, s[3] = {S.x, S.y, S.z}, t[3] = {T.x, T.y, T.z};
            Exp n = orient3dExp(p, r, s, t);
            Exp oq = orient3dExp(q, r, s, t);
            Exp d = expSub(n, oq);
            if (d.sign() < 0) { d.negate(); n.negate(); }
            Exp px; px.set(P.x); Exp py; py.set(P.y); Exp pz; pz.set(P.z);
            Exp dx = expDiff2(Q.x, P.x), dy = expDiff2(Q.y, P.y), dz = expDiff2(Q.z, P.z);
            e.hx = expAdd(expMul(px, d), expMul(dx, n));
            e.hy = expAdd(expMul(py, d), expMul(dy, n));
            e.hz = expAdd(expMul(pz, d), expMul(dz, n));
            e.hw = d;
        } else {
            auto planeOf = [&](uint32_t i0, uint32_t i1, uint32_t i2, Exp& nx, Exp& ny, Exp& nz, Exp& pd) {
                const ExactPt& A = pts[i0]; const ExactPt& B = pts[i1]; const ExactPt& C = pts[i2];
                Exp ux = expDiff2(B.x, A.x), uy = expDiff2(B.y, A.y), uz = expDiff2(B.z, A.z);
                Exp vx = expDiff2(C.x, A.x), vy = expDiff2(C.y, A.y), vz = expDiff2(C.z, A.z);
                nx = expSub(expMul(uy, vz), expMul(uz, vy));
                ny = expSub(expMul(uz, vx), expMul(ux, vz));
                nz = expSub(expMul(ux, vy), expMul(uy, vx));
                Exp ax; ax.set(A.x); Exp ay; ay.set(A.y); Exp az; az.set(A.z);
                pd = expAdd(expAdd(expMul(nx, ax), expMul(ny, ay)), expMul(nz, az));
            };
            Exp n1x, n1y, n1z, d1, n2x, n2y, n2z, d2, n3x, n3y, n3z, d3;
            planeOf(pt.refs[0], pt.refs[1], pt.refs[2], n1x, n1y, n1z, d1);
            planeOf(pt.refs[3], pt.refs[4], pt.refs[5], n2x, n2y, n2z, d2);
            planeOf(pt.refs[6], pt.refs[7], pt.refs[8], n3x, n3y, n3z, d3);
            Exp c23x = expSub(expMul(n2y, n3z), expMul(n2z, n3y));
            Exp c23y = expSub(expMul(n2z, n3x), expMul(n2x, n3z));
            Exp c23z = expSub(expMul(n2x, n3y), expMul(n2y, n3x));
            Exp c31x = expSub(expMul(n3y, n1z), expMul(n3z, n1y));
            Exp c31y = expSub(expMul(n3z, n1x), expMul(n3x, n1z));
            Exp c31z = expSub(expMul(n3x, n1y), expMul(n3y, n1x));
            Exp c12x = expSub(expMul(n1y, n2z), expMul(n1z, n2y));
            Exp c12y = expSub(expMul(n1z, n2x), expMul(n1x, n2z));
            Exp c12z = expSub(expMul(n1x, n2y), expMul(n1y, n2x));
            Exp w = expAdd(expAdd(expMul(n1x, c23x), expMul(n1y, c23y)), expMul(n1z, c23z));
            e.hx = expAdd(expAdd(expMul(d1, c23x), expMul(d2, c31x)), expMul(d3, c12x));
            e.hy = expAdd(expAdd(expMul(d1, c23y), expMul(d2, c31y)), expMul(d3, c12y));
            e.hz = expAdd(expAdd(expMul(d1, c23z), expMul(d2, c31z)), expMul(d3, c12z));
            if (w.sign() < 0) { w.negate(); e.hx.negate(); e.hy.negate(); e.hz.negate(); }
            e.hw = w;
        }
        int32_t eid = (int32_t)exps.size();
        exps.push_back(e);
        pts[id].expIdx = eid;
        return exps[(size_t)eid];
    }
};

static inline bool makeLPI(ExactPool& pool, uint32_t ip, uint32_t iq, uint32_t ir, uint32_t is, uint32_t it, ExactPt& out) {
    const ExactPt& P = pool[ip]; const ExactPt& Q = pool[iq];
    const ExactPt& R = pool[ir]; const ExactPt& S = pool[is]; const ExactPt& T = pool[it];
    double ux = S.x-R.x, uy = S.y-R.y, uz = S.z-R.z;
    double vx = T.x-R.x, vy = T.y-R.y, vz = T.z-R.z;
    double nx = uy*vz - uz*vy, ny = uz*vx - ux*vz, nz = ux*vy - uy*vx;
    double px = P.x-R.x, py = P.y-R.y, pz = P.z-R.z;
    double dx = Q.x-P.x, dy = Q.y-P.y, dz = Q.z-P.z;
    double num = -(nx*px + ny*py + nz*pz);
    double den = nx*dx + ny*dy + nz*dz;
    out = ExactPt();
    out.kind = ExactPt::LPI;
    out.refs[0] = ip; out.refs[1] = iq; out.refs[2] = ir; out.refs[3] = is; out.refs[4] = it;
    double scale = (std::fabs(nx) + std::fabs(ny) + std::fabs(nz)) * (std::fabs(dx) + std::fabs(dy) + std::fabs(dz));
    if (std::fabs(den) > 1e-11 * scale + 1e-30) {
        double alpha = num / den;
        out.x = P.x + alpha * dx;
        out.y = P.y + alpha * dy;
        out.z = P.z + alpha * dz;
        double mag = std::max({1.0, std::fabs(out.x), std::fabs(out.y), std::fabs(out.z), std::fabs(dx), std::fabs(dy), std::fabs(dz)});
        out.err = 1e-11 * mag * (scale / std::fabs(den) + 1.0);
        return true;
    }
    uint32_t tid = pool.push(out);
    const ExactExp4& e = pool.ensureExp(tid);
    bool ok = (e.hw.sign() != 0);
    if (ok) {
        double invW = 1.0 / e.hw.estimate();
        out.x = e.hx.estimate() * invW;
        out.y = e.hy.estimate() * invW;
        out.z = e.hz.estimate() * invW;
        out.err = 1e-12 * std::max({1.0, std::fabs(out.x), std::fabs(out.y), std::fabs(out.z)});
        out.expIdx = pool[tid].expIdx;
    }
    pool.pop();
    return ok;
}

static inline bool makeTPI(ExactPool& pool,
                           uint32_t a0, uint32_t a1, uint32_t a2,
                           uint32_t b0, uint32_t b1, uint32_t b2,
                           uint32_t c0, uint32_t c1, uint32_t c2,
                           ExactPt& out) {
    auto pN = [&](uint32_t i0, uint32_t i1, uint32_t i2, double n[3], double& d) {
        const ExactPt& A = pool[i0]; const ExactPt& B = pool[i1]; const ExactPt& C = pool[i2];
        double ux = B.x-A.x, uy = B.y-A.y, uz = B.z-A.z;
        double vx = C.x-A.x, vy = C.y-A.y, vz = C.z-A.z;
        n[0] = uy*vz - uz*vy; n[1] = uz*vx - ux*vz; n[2] = ux*vy - uy*vx;
        d = n[0]*A.x + n[1]*A.y + n[2]*A.z;
    };
    double n1[3], n2[3], n3[3], d1, d2, d3;
    pN(a0, a1, a2, n1, d1); pN(b0, b1, b2, n2, d2); pN(c0, c1, c2, n3, d3);
    double c23[3] = {n2[1]*n3[2]-n2[2]*n3[1], n2[2]*n3[0]-n2[0]*n3[2], n2[0]*n3[1]-n2[1]*n3[0]};
    double c31[3] = {n3[1]*n1[2]-n3[2]*n1[1], n3[2]*n1[0]-n3[0]*n1[2], n3[0]*n1[1]-n3[1]*n1[0]};
    double c12[3] = {n1[1]*n2[2]-n1[2]*n2[1], n1[2]*n2[0]-n1[0]*n2[2], n1[0]*n2[1]-n1[1]*n2[0]};
    double w = n1[0]*c23[0] + n1[1]*c23[1] + n1[2]*c23[2];
    out = ExactPt();
    out.kind = ExactPt::TPI;
    out.refs[0]=a0; out.refs[1]=a1; out.refs[2]=a2;
    out.refs[3]=b0; out.refs[4]=b1; out.refs[5]=b2;
    out.refs[6]=c0; out.refs[7]=c1; out.refs[8]=c2;
    double scale = (std::fabs(n1[0])+std::fabs(n1[1])+std::fabs(n1[2])) * (std::fabs(c23[0])+std::fabs(c23[1])+std::fabs(c23[2]));
    if (std::fabs(w) > 1e-11 * scale + 1e-30) {
        double invW = 1.0 / w;
        out.x = (d1*c23[0] + d2*c31[0] + d3*c12[0]) * invW;
        out.y = (d1*c23[1] + d2*c31[1] + d3*c12[1]) * invW;
        out.z = (d1*c23[2] + d2*c31[2] + d3*c12[2]) * invW;
        double mag = std::max({1.0, std::fabs(out.x), std::fabs(out.y), std::fabs(out.z)});
        out.err = 1e-10 * mag * (scale / std::fabs(w) + 1.0);
        return true;
    }
    uint32_t tid = pool.push(out);
    const ExactExp4& e = pool.ensureExp(tid);
    bool ok = (e.hw.sign() != 0);
    if (ok) {
        double invW = 1.0 / e.hw.estimate();
        out.x = e.hx.estimate() * invW;
        out.y = e.hy.estimate() * invW;
        out.z = e.hz.estimate() * invW;
        out.err = 1e-12 * std::max({1.0, std::fabs(out.x), std::fabs(out.y), std::fabs(out.z)});
        out.expIdx = pool[tid].expIdx;
    }
    pool.pop();
    return ok;
}

static inline bool pointEqIndirect(ExactPool& pool, uint32_t ia, uint32_t ib) {
    if (ia == ib) return true;
    const ExactPt& A = pool[ia]; const ExactPt& B = pool[ib];
    if (A.kind == ExactPt::EXPLICIT && B.kind == ExactPt::EXPLICIT) {
        return A.x == B.x && A.y == B.y && A.z == B.z;
    }
    double tol = (A.err + B.err) * 8.0 + 1e-12;
    if (std::fabs(A.x - B.x) > tol || std::fabs(A.y - B.y) > tol || std::fabs(A.z - B.z) > tol) return false;
    const ExactExp4& eA = pool.ensureExp(ia);
    const ExactExp4& eB = pool.ensureExp(ib);
    if (expSub(expMul(eA.hx, eB.hw), expMul(eB.hx, eA.hw)).sign() != 0) return false;
    if (expSub(expMul(eA.hy, eB.hw), expMul(eB.hy, eA.hw)).sign() != 0) return false;
    return expSub(expMul(eA.hz, eB.hw), expMul(eB.hz, eA.hw)).sign() == 0;
}

static inline int orient2dIndirect(ExactPool& pool, uint32_t ia, uint32_t ib, uint32_t ic, int uA, int vA) {
    if (ia == ib || ib == ic || ic == ia) return 0;
    const ExactPt& A = pool[ia]; const ExactPt& B = pool[ib]; const ExactPt& C = pool[ic];
    double pa[2] = {A.coord(uA), A.coord(vA)};
    double pb[2] = {B.coord(uA), B.coord(vA)};
    double pc[2] = {C.coord(uA), C.coord(vA)};
    if (A.kind == ExactPt::EXPLICIT && B.kind == ExactPt::EXPLICIT && C.kind == ExactPt::EXPLICIT) {
        return orient2d(pa, pb, pc);
    }
    double ax = pa[0] - pc[0], ay = pa[1] - pc[1];
    double bx = pb[0] - pc[0], by = pb[1] - pc[1];
    double det = ax * by - ay * bx;
    double maxE = A.err + B.err + C.err;
    double span = std::fabs(ax) + std::fabs(ay) + std::fabs(bx) + std::fabs(by) + maxE;
    double errBnd = (std::fabs(ax * by) + std::fabs(ay * bx)) * 1e-14 + maxE * span * 8.0;
    if (det > errBnd) return 1;
    if (det < -errBnd) return -1;
    const ExactExp4& eA = pool.ensureExp(ia);
    const ExactExp4& eB = pool.ensureExp(ib);
    const ExactExp4& eC = pool.ensureExp(ic);
    Exp dax = expSub(expMul(eA.hCoord(uA), eC.hw), expMul(eC.hCoord(uA), eA.hw));
    Exp day = expSub(expMul(eA.hCoord(vA), eC.hw), expMul(eC.hCoord(vA), eA.hw));
    Exp dbx = expSub(expMul(eB.hCoord(uA), eC.hw), expMul(eC.hCoord(uA), eB.hw));
    Exp dby = expSub(expMul(eB.hCoord(vA), eC.hw), expMul(eC.hCoord(vA), eB.hw));
    return expSub(expMul(dax, dby), expMul(day, dbx)).sign();
}

static inline int orient3dIndirect(ExactPool& pool, uint32_t ia, uint32_t ib, uint32_t ic, uint32_t id) {
    if (ia == ib || ia == ic || ia == id || ib == ic || ib == id || ic == id) return 0;
    const ExactPt& A = pool[ia]; const ExactPt& B = pool[ib]; const ExactPt& C = pool[ic]; const ExactPt& D = pool[id];
    double pa[3] = {A.x, A.y, A.z}, pb[3] = {B.x, B.y, B.z}, pc[3] = {C.x, C.y, C.z}, pd[3] = {D.x, D.y, D.z};
    if (A.kind == ExactPt::EXPLICIT && B.kind == ExactPt::EXPLICIT && C.kind == ExactPt::EXPLICIT && D.kind == ExactPt::EXPLICIT) {
        return orient3d(pa, pb, pc, pd);
    }
    double adx = pa[0]-pd[0], bdx = pb[0]-pd[0], cdx = pc[0]-pd[0];
    double ady = pa[1]-pd[1], bdy = pb[1]-pd[1], cdy = pc[1]-pd[1];
    double adz = pa[2]-pd[2], bdz = pb[2]-pd[2], cdz = pc[2]-pd[2];
    double bc = bdx*cdy - cdx*bdy, ca = cdx*ady - adx*cdy, ab = adx*bdy - bdx*ady;
    double det = adz*bc + bdz*ca + cdz*ab;
    double maxE = A.err + B.err + C.err + D.err;
    double span = std::max({std::fabs(adx), std::fabs(ady), std::fabs(adz),
                            std::fabs(bdx), std::fabs(bdy), std::fabs(bdz),
                            std::fabs(cdx), std::fabs(cdy), std::fabs(cdz), maxE});
    double errBnd = (std::fabs(adz*bc) + std::fabs(bdz*ca) + std::fabs(cdz*ab)) * 1e-13 + maxE * span * span * 24.0;
    if (det > errBnd) return 1;
    if (det < -errBnd) return -1;
    const ExactExp4& eA = pool.ensureExp(ia);
    const ExactExp4& eB = pool.ensureExp(ib);
    const ExactExp4& eC = pool.ensureExp(ic);
    const ExactExp4& eD = pool.ensureExp(id);
    Exp eax = expSub(expMul(eA.hx, eD.hw), expMul(eD.hx, eA.hw));
    Exp eay = expSub(expMul(eA.hy, eD.hw), expMul(eD.hy, eA.hw));
    Exp eaz = expSub(expMul(eA.hz, eD.hw), expMul(eD.hz, eA.hw));
    Exp ebx = expSub(expMul(eB.hx, eD.hw), expMul(eD.hx, eB.hw));
    Exp eby = expSub(expMul(eB.hy, eD.hw), expMul(eD.hy, eB.hw));
    Exp ebz = expSub(expMul(eB.hz, eD.hw), expMul(eD.hz, eB.hw));
    Exp ecx = expSub(expMul(eC.hx, eD.hw), expMul(eD.hx, eC.hw));
    Exp ecy = expSub(expMul(eC.hy, eD.hw), expMul(eD.hy, eC.hw));
    Exp ecz = expSub(expMul(eC.hz, eD.hw), expMul(eD.hz, eC.hw));
    Exp ebc = expSub(expMul(ebx, ecy), expMul(ecx, eby));
    Exp eca = expSub(expMul(ecx, eay), expMul(eax, ecy));
    Exp eab = expSub(expMul(eax, eby), expMul(ebx, eay));
    return expAdd(expAdd(expMul(eaz, ebc), expMul(ebz, eca)), expMul(ecz, eab)).sign();
}

static inline int incircleIndirect(ExactPool& pool, uint32_t ia, uint32_t ib, uint32_t ic, uint32_t id, int uA, int vA) {
    if (ia == id || ib == id || ic == id) return 0;
    const ExactPt& A = pool[ia]; const ExactPt& B = pool[ib]; const ExactPt& C = pool[ic]; const ExactPt& D = pool[id];
    double pa[2] = {A.coord(uA), A.coord(vA)};
    double pb[2] = {B.coord(uA), B.coord(vA)};
    double pc[2] = {C.coord(uA), C.coord(vA)};
    double pd[2] = {D.coord(uA), D.coord(vA)};
    if (A.kind == ExactPt::EXPLICIT && B.kind == ExactPt::EXPLICIT && C.kind == ExactPt::EXPLICIT && D.kind == ExactPt::EXPLICIT) {
        return incircle(pa, pb, pc, pd);
    }
    double adx = pa[0]-pd[0], ady = pa[1]-pd[1];
    double bdx = pb[0]-pd[0], bdy = pb[1]-pd[1];
    double cdx = pc[0]-pd[0], cdy = pc[1]-pd[1];
    double al = adx*adx + ady*ady, bl = bdx*bdx + bdy*bdy, cl = cdx*cdx + cdy*cdy;
    double bc = bdx*cdy - cdx*bdy, ca = cdx*ady - adx*cdy, ab = adx*bdy - bdx*ady;
    double det = al*bc + bl*ca + cl*ab;
    double maxE = A.err + B.err + C.err + D.err;
    double span = std::max({std::fabs(adx), std::fabs(ady), std::fabs(bdx), std::fabs(bdy), std::fabs(cdx), std::fabs(cdy), maxE});
    double errBnd = (std::fabs(al*bc) + std::fabs(bl*ca) + std::fabs(cl*ab)) * 1e-13 + maxE * span * span * span * 48.0;
    if (det > errBnd) return 1;
    if (det < -errBnd) return -1;
    const ExactExp4& eA = pool.ensureExp(ia);
    const ExactExp4& eB = pool.ensureExp(ib);
    const ExactExp4& eC = pool.ensureExp(ic);
    const ExactExp4& eD = pool.ensureExp(id);
    Exp dax = expSub(expMul(eA.hCoord(uA), eD.hw), expMul(eD.hCoord(uA), eA.hw));
    Exp day = expSub(expMul(eA.hCoord(vA), eD.hw), expMul(eD.hCoord(vA), eA.hw));
    Exp dbx = expSub(expMul(eB.hCoord(uA), eD.hw), expMul(eD.hCoord(uA), eB.hw));
    Exp dby = expSub(expMul(eB.hCoord(vA), eD.hw), expMul(eD.hCoord(vA), eB.hw));
    Exp dcx = expSub(expMul(eC.hCoord(uA), eD.hw), expMul(eD.hCoord(uA), eC.hw));
    Exp dcy = expSub(expMul(eC.hCoord(vA), eD.hw), expMul(eD.hCoord(vA), eC.hw));
    Exp eal = expAdd(expMul(dax, dax), expMul(day, day));
    Exp ebl = expAdd(expMul(dbx, dbx), expMul(dby, dby));
    Exp ecl = expAdd(expMul(dcx, dcx), expMul(dcy, dcy));
    Exp t1 = expMul(eal, expSub(expMul(dbx, dcy), expMul(dcx, dby)));
    Exp t2 = expMul(ebl, expSub(expMul(dcx, day), expMul(dax, dcy)));
    Exp t3 = expMul(ecl, expSub(expMul(dax, dby), expMul(dbx, day)));
    Exp s1 = expMul(t1, expMul(eB.hw, eC.hw));
    Exp s2 = expMul(t2, expMul(eC.hw, eA.hw));
    Exp s3 = expMul(t3, expMul(eA.hw, eB.hw));
    return expAdd(expAdd(s1, s2), s3).sign();
}

static inline int incircleSoS(ExactPool& pool, uint32_t ia, uint32_t ib, uint32_t ic, uint32_t id, int uA, int vA) {
    int r = incircleIndirect(pool, ia, ib, ic, id, uA, vA);
    if (r != 0) return r;
    uint32_t ids[4] = {ia, ib, ic, id};
    int sign = 1;
    for (int i = 0; i < 4; ++i) {
        for (int j = i + 1; j < 4; ++j) {
            if (ids[i] > ids[j]) { std::swap(ids[i], ids[j]); sign = -sign; }
        }
    }
    int o = orient2dIndirect(pool, ids[1], ids[2], ids[3], uA, vA);
    if (o != 0) return sign * o;
    o = orient2dIndirect(pool, ids[0], ids[2], ids[3], uA, vA);
    if (o != 0) return -sign * o;
    o = orient2dIndirect(pool, ids[0], ids[1], ids[3], uA, vA);
    if (o != 0) return sign * o;
    return sign;
}

}

#ifdef __wasm_simd128__
#endif

namespace qorcut_apex {

static inline uint64_t apexMix64(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

struct FlatHash64 {
    static constexpr uint64_t EMPTY = 0xFFFFFFFFFFFFFFFFULL;
    std::vector<uint64_t> keys;
    std::vector<int32_t> vals;
    size_t mask = 0, count = 0;

    void clear() {
        std::vector<uint64_t>().swap(keys);
        std::vector<int32_t>().swap(vals);
        mask = 0; count = 0;
    }
    void init(size_t expected) {
        size_t cap = 64;
        while (cap < expected * 2) cap <<= 1;
        keys.assign(cap, EMPTY);
        vals.assign(cap, 0);
        mask = cap - 1; count = 0;
    }
    inline int32_t* find(uint64_t k) {
        if (!mask) return nullptr;
        if (k == EMPTY) k ^= 1;
        size_t i = (size_t)apexMix64(k) & mask;
        while (true) {
            uint64_t cur = keys[i];
            if (cur == k) return &vals[i];
            if (cur == EMPTY) return nullptr;
            i = (i + 1) & mask;
        }
    }
    inline int32_t& upsert(uint64_t k, int32_t defVal) {
        if (!mask) init(128);
        if (k == EMPTY) k ^= 1;
        if ((count + 1) * 10 >= keys.size() * 7) {
            std::vector<uint64_t> ok; std::vector<int32_t> ov;
            ok.swap(keys); ov.swap(vals);
            size_t ncap = ok.size() << 1;
            keys.assign(ncap, EMPTY); vals.assign(ncap, 0);
            mask = ncap - 1; count = 0;
            for (size_t j = 0; j < ok.size(); ++j) {
                if (ok[j] != EMPTY) upsert(ok[j], ov[j]);
            }
        }
        size_t i = (size_t)apexMix64(k) & mask;
        while (true) {
            uint64_t cur = keys[i];
            if (cur == k) return vals[i];
            if (cur == EMPTY) {
                keys[i] = k; vals[i] = defVal; count++;
                return vals[i];
            }
            i = (i + 1) & mask;
        }
    }
};

struct SpatialBucketMap {
    static constexpr uint64_t EMPTY = 0xFFFFFFFFFFFFFFFFULL;
    std::vector<uint64_t> keys;
    std::vector<int32_t> heads;
    std::vector<uint32_t> nodeVal;
    std::vector<int32_t> nodeNext;
    size_t mask = 0, count = 0;

    void clear() {
        std::vector<uint64_t>().swap(keys);
        std::vector<int32_t>().swap(heads);
        std::vector<uint32_t>().swap(nodeVal);
        std::vector<int32_t>().swap(nodeNext);
        mask = 0; count = 0;
    }
    void init(size_t expected) {
        size_t cap = 64;
        while (cap < expected * 2) cap <<= 1;
        keys.assign(cap, EMPTY);
        heads.assign(cap, -1);
        mask = cap - 1; count = 0;
    }
    static inline uint64_t hashCell(int64_t x, int64_t y, int64_t z) {
        uint64_t h = apexMix64((uint64_t)x) ^ apexMix64((uint64_t)y + 0x9e3779b97f4a7c15ULL) ^ apexMix64((uint64_t)z + 0xbf58476d1ce4e5b9ULL);
        return h == EMPTY ? (h ^ 1) : h;
    }
    void rehash() {
        size_t ncap = keys.empty() ? 1024 : (keys.size() << 1);
        std::vector<uint64_t> ok; std::vector<int32_t> oh;
        ok.swap(keys); oh.swap(heads);
        keys.assign(ncap, EMPTY); heads.assign(ncap, -1);
        mask = ncap - 1; count = 0;
        for (size_t j = 0; j < ok.size(); ++j) {
            if (ok[j] == EMPTY) continue;
            size_t i = (size_t)ok[j] & mask;
            while (keys[i] != EMPTY) i = (i + 1) & mask;
            keys[i] = ok[j]; heads[i] = oh[j]; count++;
        }
    }
    inline int32_t findHead(int64_t x, int64_t y, int64_t z) const {
        if (!mask) return -1;
        uint64_t k = hashCell(x, y, z);
        size_t i = (size_t)k & mask;
        while (true) {
            uint64_t cur = keys[i];
            if (cur == EMPTY) return -1;
            if (cur == k) return heads[i];
            i = (i + 1) & mask;
        }
    }
    inline void push(int64_t x, int64_t y, int64_t z, uint32_t val) {
        if (!mask) init(1024);
        if ((count + 1) * 10 >= keys.size() * 7) rehash();
        uint64_t k = hashCell(x, y, z);
        size_t i = (size_t)k & mask;
        while (true) {
            uint64_t cur = keys[i];
            if (cur == EMPTY) {
                int32_t nid = (int32_t)nodeVal.size();
                nodeVal.push_back(val); nodeNext.push_back(-1);
                keys[i] = k; heads[i] = nid; count++;
                return;
            }
            if (cur == k) {
                int32_t nid = (int32_t)nodeVal.size();
                nodeVal.push_back(val); nodeNext.push_back(heads[i]);
                heads[i] = nid;
                return;
            }
            i = (i + 1) & mask;
        }
    }
};

struct QBVH4 {
    struct alignas(16) Node {
        float minX[4], minY[4], minZ[4];
        float maxX[4], maxY[4], maxZ[4];
        int32_t child[4];
        uint32_t leafStart[4];
        uint32_t leafCount[4];
    };
    struct BItem {
        float b[6];
        float c[3];
        uint32_t id;
    };
    std::vector<Node> nodes;
    std::vector<uint32_t> order;
    float rootBox[6] = {0, 0, 0, 0, 0, 0};

    void clear() {
        std::vector<Node>().swap(nodes);
        std::vector<uint32_t>().swap(order);
    }

    static inline uint32_t simdOverlapMask4(const Node& nd, const float q[6]) {
#ifdef __wasm_simd128__
        v128_t qx0 = wasm_f32x4_splat(q[0]), qy0 = wasm_f32x4_splat(q[1]), qz0 = wasm_f32x4_splat(q[2]);
        v128_t qx1 = wasm_f32x4_splat(q[3]), qy1 = wasm_f32x4_splat(q[4]), qz1 = wasm_f32x4_splat(q[5]);
        v128_t m = wasm_v128_and(wasm_f32x4_le(wasm_v128_load(nd.minX), qx1), wasm_f32x4_ge(wasm_v128_load(nd.maxX), qx0));
        m = wasm_v128_and(m, wasm_f32x4_le(wasm_v128_load(nd.minY), qy1));
        m = wasm_v128_and(m, wasm_f32x4_ge(wasm_v128_load(nd.maxY), qy0));
        m = wasm_v128_and(m, wasm_f32x4_le(wasm_v128_load(nd.minZ), qz1));
        m = wasm_v128_and(m, wasm_f32x4_ge(wasm_v128_load(nd.maxZ), qz0));
        return (uint32_t)wasm_i32x4_bitmask(m);
#else
        uint32_t mask = 0;
        for (int k = 0; k < 4; ++k) {
            if (nd.minX[k] <= q[3] && nd.maxX[k] >= q[0] &&
                nd.minY[k] <= q[4] && nd.maxY[k] >= q[1] &&
                nd.minZ[k] <= q[5] && nd.maxZ[k] >= q[2]) {
                mask |= (1u << k);
            }
        }
        return mask;
#endif
    }

    static inline bool boxOverlapF(const float a[6], const float b[6]) {
        return a[0] <= b[3] && a[3] >= b[0] &&
               a[1] <= b[4] && a[4] >= b[1] &&
               a[2] <= b[5] && a[5] >= b[2];
    }

    void build(const std::vector<float>& triBoxes, size_t nT) {
        nodes.clear();
        order.resize(nT);
        if (!nT) return;
        std::vector<BItem> items(nT);
        float rx0 = 1e30f, ry0 = 1e30f, rz0 = 1e30f, rx1 = -1e30f, ry1 = -1e30f, rz1 = -1e30f;
        for (size_t i = 0; i < nT; ++i) {
            const float* pb = &triBoxes[i * 6];
            BItem& it = items[i];
            it.b[0] = pb[0]; it.b[1] = pb[1]; it.b[2] = pb[2];
            it.b[3] = pb[3]; it.b[4] = pb[4]; it.b[5] = pb[5];
            it.c[0] = 0.5f * (pb[0] + pb[3]);
            it.c[1] = 0.5f * (pb[1] + pb[4]);
            it.c[2] = 0.5f * (pb[2] + pb[5]);
            it.id = (uint32_t)i;
            if (pb[0] < rx0) rx0 = pb[0];
            if (pb[1] < ry0) ry0 = pb[1];
            if (pb[2] < rz0) rz0 = pb[2];
            if (pb[3] > rx1) rx1 = pb[3];
            if (pb[4] > ry1) ry1 = pb[4];
            if (pb[5] > rz1) rz1 = pb[5];
        }
        rootBox[0] = rx0; rootBox[1] = ry0; rootBox[2] = rz0;
        rootBox[3] = rx1; rootBox[4] = ry1; rootBox[5] = rz1;
        nodes.reserve(nT / 8 + 32);
        buildNode(items, 0, (uint32_t)nT);
        for (size_t i = 0; i < nT; ++i) order[i] = items[i].id;
    }

    void buildFiltered(const std::vector<float>& triBoxes, size_t nT, const float filterBox[6]) {
        nodes.clear();
        order.clear();
        if (!nT) return;
        std::vector<BItem> items;
        items.reserve(nT / 4 + 64);
        float rx0 = 1e30f, ry0 = 1e30f, rz0 = 1e30f, rx1 = -1e30f, ry1 = -1e30f, rz1 = -1e30f;
        const float fx0 = filterBox[0], fy0 = filterBox[1], fz0 = filterBox[2];
        const float fx1 = filterBox[3], fy1 = filterBox[4], fz1 = filterBox[5];
        for (size_t i = 0; i < nT; ++i) {
            const float* pb = &triBoxes[i * 6];
            if (pb[0] > fx1 || pb[3] < fx0 || pb[1] > fy1 || pb[4] < fy0 || pb[2] > fz1 || pb[5] < fz0) continue;
            BItem it;
            it.b[0] = pb[0]; it.b[1] = pb[1]; it.b[2] = pb[2];
            it.b[3] = pb[3]; it.b[4] = pb[4]; it.b[5] = pb[5];
            it.c[0] = 0.5f * (pb[0] + pb[3]);
            it.c[1] = 0.5f * (pb[1] + pb[4]);
            it.c[2] = 0.5f * (pb[2] + pb[5]);
            it.id = (uint32_t)i;
            items.push_back(it);
            if (pb[0] < rx0) rx0 = pb[0];
            if (pb[1] < ry0) ry0 = pb[1];
            if (pb[2] < rz0) rz0 = pb[2];
            if (pb[3] > rx1) rx1 = pb[3];
            if (pb[4] > ry1) ry1 = pb[4];
            if (pb[5] > rz1) rz1 = pb[5];
        }
        size_t nF = items.size();
        if (!nF) return;
        rootBox[0] = rx0; rootBox[1] = ry0; rootBox[2] = rz0;
        rootBox[3] = rx1; rootBox[4] = ry1; rootBox[5] = rz1;
        order.resize(nF);
        nodes.reserve(nF / 8 + 32);
        buildNode(items, 0, (uint32_t)nF);
        for (size_t i = 0; i < nF; ++i) order[i] = items[i].id;
    }

    static inline uint32_t splitRange(std::vector<BItem>& items, uint32_t s, uint32_t e) {
        float cx0 = 1e30f, cy0 = 1e30f, cz0 = 1e30f, cx1 = -1e30f, cy1 = -1e30f, cz1 = -1e30f;
        for (uint32_t i = s; i < e; ++i) {
            const float* c = items[i].c;
            if (c[0] < cx0) cx0 = c[0];
            if (c[0] > cx1) cx1 = c[0];
            if (c[1] < cy0) cy0 = c[1];
            if (c[1] > cy1) cy1 = c[1];
            if (c[2] < cz0) cz0 = c[2];
            if (c[2] > cz1) cz1 = c[2];
        }
        float ex = cx1 - cx0, ey = cy1 - cy0, ez = cz1 - cz0;
        int axis = (ex >= ey && ex >= ez) ? 0 : ((ey >= ez) ? 1 : 2);
        float mid = (axis == 0) ? 0.5f * (cx0 + cx1) : ((axis == 1) ? 0.5f * (cy0 + cy1) : 0.5f * (cz0 + cz1));
        uint32_t i = s, j = e;
        while (i < j) {
            if (items[i].c[axis] < mid) { ++i; }
            else { --j; std::swap(items[i], items[j]); }
        }
        if (i == s || i == e) i = s + ((e - s) >> 1);
        return i;
    }

    static inline void computeRangeBox(const std::vector<BItem>& items, uint32_t s, uint32_t e, float out[6]) {
        float x0 = 1e30f, y0 = 1e30f, z0 = 1e30f, x1 = -1e30f, y1 = -1e30f, z1 = -1e30f;
        for (uint32_t i = s; i < e; ++i) {
            const float* b = items[i].b;
            if (b[0] < x0) x0 = b[0];
            if (b[1] < y0) y0 = b[1];
            if (b[2] < z0) z0 = b[2];
            if (b[3] > x1) x1 = b[3];
            if (b[4] > y1) y1 = b[4];
            if (b[5] > z1) z1 = b[5];
        }
        out[0] = x0; out[1] = y0; out[2] = z0; out[3] = x1; out[4] = y1; out[5] = z1;
    }

    int32_t buildNode(std::vector<BItem>& items, uint32_t s, uint32_t e) {
        int32_t nid = (int32_t)nodes.size();
        nodes.push_back({});
        for (int k = 0; k < 4; ++k) {
            nodes[nid].minX[k] = 1e30f; nodes[nid].minY[k] = 1e30f; nodes[nid].minZ[k] = 1e30f;
            nodes[nid].maxX[k] = -1e30f; nodes[nid].maxY[k] = -1e30f; nodes[nid].maxZ[k] = -1e30f;
            nodes[nid].child[k] = -2;
            nodes[nid].leafStart[k] = 0;
            nodes[nid].leafCount[k] = 0;
        }
        uint32_t rs[4] = {0}, re[4] = {0};
        int nCh = 0;
        uint32_t cnt = e - s;
        if (cnt <= 8) {
            rs[0] = s; re[0] = e; nCh = 1;
        } else {
            uint32_t m = splitRange(items, s, e);
            if (m - s <= 8) {
                rs[nCh] = s; re[nCh] = m; nCh++;
            } else {
                uint32_t ml = splitRange(items, s, m);
                rs[nCh] = s; re[nCh] = ml; nCh++;
                rs[nCh] = ml; re[nCh] = m; nCh++;
            }
            if (e - m <= 8) {
                rs[nCh] = m; re[nCh] = e; nCh++;
            } else {
                uint32_t mr = splitRange(items, m, e);
                rs[nCh] = m; re[nCh] = mr; nCh++;
                rs[nCh] = mr; re[nCh] = e; nCh++;
            }
        }
        for (int k = 0; k < nCh; ++k) {
            float cb[6];
            computeRangeBox(items, rs[k], re[k], cb);
            nodes[nid].minX[k] = cb[0]; nodes[nid].minY[k] = cb[1]; nodes[nid].minZ[k] = cb[2];
            nodes[nid].maxX[k] = cb[3]; nodes[nid].maxY[k] = cb[4]; nodes[nid].maxZ[k] = cb[5];
            uint32_t cCnt = re[k] - rs[k];
            if (cCnt <= 8) {
                nodes[nid].child[k] = -1;
                nodes[nid].leafStart[k] = rs[k];
                nodes[nid].leafCount[k] = cCnt;
            } else {
                int32_t cid = buildNode(items, rs[k], re[k]);
                nodes[nid].child[k] = cid;
            }
        }
        return nid;
    }

    void queryBox(const float q[6], const std::vector<float>& triBoxes, std::vector<uint32_t>& outHits) const {
        if (nodes.empty() || !boxOverlapF(rootBox, q)) return;
        int32_t st[128];
        int sp = 0;
        st[sp++] = 0;
        while (sp > 0) {
            const Node& nd = nodes[st[--sp]];
            uint32_t mask = simdOverlapMask4(nd, q);
            while (mask) {
                int k = __builtin_ctz(mask);
                mask &= mask - 1;
                int32_t ch = nd.child[k];
                if (ch == -1) {
                    uint32_t s = nd.leafStart[k], en = s + nd.leafCount[k];
                    for (uint32_t i = s; i < en; ++i) {
                        uint32_t tid = order[i];
                        if (boxOverlapF(&triBoxes[tid * 6], q)) outHits.push_back(tid);
                    }
                } else if (ch >= 0) {
                    st[sp++] = ch;
                }
            }
        }
    }

    static void collectOverlaps(const QBVH4& bvhA, const std::vector<float>& boxesA,
                                const QBVH4& bvhB, const std::vector<float>& boxesB,
                                std::vector<std::pair<uint32_t, uint32_t>>& outPairs) {
        outPairs.clear();
        if (bvhA.nodes.empty() || bvhB.nodes.empty()) return;
        if (!boxOverlapF(bvhA.rootBox, bvhB.rootBox)) return;
        struct StackItem { int32_t a, b; int8_t ka, kb; };
        std::vector<StackItem> st;
        st.reserve(256);
        auto pushNodePair = [&](int32_t na, int32_t nb) {
            const Node& A = bvhA.nodes[na];
            const Node& B = bvhB.nodes[nb];
            for (int ka = 0; ka < 4; ++ka) {
                if (A.child[ka] == -2) continue;
                float ba[6] = {A.minX[ka], A.minY[ka], A.minZ[ka], A.maxX[ka], A.maxY[ka], A.maxZ[ka]};
                uint32_t m = simdOverlapMask4(B, ba);
                while (m) {
                    int kb = __builtin_ctz(m);
                    m &= m - 1;
                    if (B.child[kb] == -2) continue;
                    st.push_back({na, nb, (int8_t)ka, (int8_t)kb});
                }
            }
        };
        pushNodePair(0, 0);
        while (!st.empty()) {
            StackItem it = st.back(); st.pop_back();
            const Node& A = bvhA.nodes[it.a];
            const Node& B = bvhB.nodes[it.b];
            int32_t ca = A.child[it.ka], cb = B.child[it.kb];
            if (ca == -1 && cb == -1) {
                uint32_t sa = A.leafStart[it.ka], ea = sa + A.leafCount[it.ka];
                uint32_t sb = B.leafStart[it.kb], eb = sb + B.leafCount[it.kb];
                for (uint32_t ia = sa; ia < ea; ++ia) {
                    uint32_t ta = bvhA.order[ia];
                    const float* ba = &boxesA[ta * 6];
                    for (uint32_t ib = sb; ib < eb; ++ib) {
                        uint32_t tb = bvhB.order[ib];
                        if (boxOverlapF(ba, &boxesB[tb * 6])) outPairs.push_back({ta, tb});
                    }
                }
            } else if (ca == -1) {
                float ba[6] = {A.minX[it.ka], A.minY[it.ka], A.minZ[it.ka], A.maxX[it.ka], A.maxY[it.ka], A.maxZ[it.ka]};
                const Node& NB = bvhB.nodes[cb];
                uint32_t m = simdOverlapMask4(NB, ba);
                while (m) {
                    int kb = __builtin_ctz(m); m &= m - 1;
                    if (NB.child[kb] != -2) st.push_back({it.a, cb, it.ka, (int8_t)kb});
                }
            } else if (cb == -1) {
                float bb[6] = {B.minX[it.kb], B.minY[it.kb], B.minZ[it.kb], B.maxX[it.kb], B.maxY[it.kb], B.maxZ[it.kb]};
                const Node& NA = bvhA.nodes[ca];
                uint32_t m = simdOverlapMask4(NA, bb);
                while (m) {
                    int ka = __builtin_ctz(m); m &= m - 1;
                    if (NA.child[ka] != -2) st.push_back({ca, it.b, (int8_t)ka, it.kb});
                }
            } else {
                float sa = (A.maxX[it.ka]-A.minX[it.ka])+(A.maxY[it.ka]-A.minY[it.ka])+(A.maxZ[it.ka]-A.minZ[it.ka]);
                float sb = (B.maxX[it.kb]-B.minX[it.kb])+(B.maxY[it.kb]-B.minY[it.kb])+(B.maxZ[it.kb]-B.minZ[it.kb]);
                if (sa >= sb) {
                    float bb[6] = {B.minX[it.kb], B.minY[it.kb], B.minZ[it.kb], B.maxX[it.kb], B.maxY[it.kb], B.maxZ[it.kb]};
                    const Node& NA = bvhA.nodes[ca];
                    uint32_t m = simdOverlapMask4(NA, bb);
                    while (m) {
                        int ka = __builtin_ctz(m); m &= m - 1;
                        if (NA.child[ka] != -2) st.push_back({ca, it.b, (int8_t)ka, it.kb});
                    }
                } else {
                    float ba[6] = {A.minX[it.ka], A.minY[it.ka], A.minZ[it.ka], A.maxX[it.ka], A.maxY[it.ka], A.maxZ[it.ka]};
                    const Node& NB = bvhB.nodes[cb];
                    uint32_t m = simdOverlapMask4(NB, ba);
                    while (m) {
                        int kb = __builtin_ctz(m); m &= m - 1;
                        if (NB.child[kb] != -2) st.push_back({it.a, cb, it.ka, (int8_t)kb});
                    }
                }
            }
        }
    }
};

struct FlatMesh {
    std::vector<uint32_t> tris;
    std::vector<float> boxes;
    std::vector<int32_t> adj;
    QBVH4 bvh;
    float fullBox[6] = {0, 0, 0, 0, 0, 0};
    bool isClosed = false;
    bool hasNonManifold = false;

    void clear() {
        std::vector<uint32_t>().swap(tris);
        std::vector<float>().swap(boxes);
        std::vector<int32_t>().swap(adj);
        bvh.clear();
        fullBox[0] = fullBox[1] = fullBox[2] = fullBox[3] = fullBox[4] = fullBox[5] = 0.0f;
        isClosed = false;
        hasNonManifold = false;
    }

    size_t triCount() const { return tris.size() / 3; }

    template <typename CoordT>
    void buildFromIndexed(const CoordT* pos, const uint32_t* idx, int32_t vCnt, int32_t tCnt,
                          ExactPool& pool, FlatHash64& explicitVertMap, double boxPad = 1e-6, const float* filterBox = nullptr) {
        clear();
        if (vCnt < 3 || tCnt < 1) return;
        std::vector<uint32_t> vIds((size_t)vCnt);
        for (int32_t i = 0; i < vCnt; ++i) {
            double dx = (double)pos[3*i], dy = (double)pos[3*i+1], dz = (double)pos[3*i+2];
            if (dx == 0.0) dx = 0.0;
            if (dy == 0.0) dy = 0.0;
            if (dz == 0.0) dz = 0.0;
            uint64_t ux, uy, uz;
            std::memcpy(&ux, &dx, 8); std::memcpy(&uy, &dy, 8); std::memcpy(&uz, &dz, 8);
            uint64_t k = apexMix64(ux) ^ apexMix64(uy + 0x9e3779b97f4a7c15ULL) ^ apexMix64(uz + 0xbf58476d1ce4e5b9ULL);
            int32_t* f = explicitVertMap.find(k);
            if (f && pool[(uint32_t)*f].x == dx && pool[(uint32_t)*f].y == dy && pool[(uint32_t)*f].z == dz) {
                vIds[i] = (uint32_t)*f;
            } else {
                uint32_t nid = (uint32_t)pool.size();
                pool.push(ExactPt::fromExplicit(dx, dy, dz));
                explicitVertMap.upsert(k, (int32_t)nid) = (int32_t)nid;
                vIds[i] = nid;
            }
        }
        size_t nVAll = pool.size();
        tris.reserve((size_t)tCnt * 3);
        boxes.reserve((size_t)tCnt * 6);
        std::vector<uint32_t> deg(nVAll + 1, 0);
        float pad = (float)boxPad;
        float gx0 = 1e30f, gy0 = 1e30f, gz0 = 1e30f, gx1 = -1e30f, gy1 = -1e30f, gz1 = -1e30f;
        for (int32_t t = 0; t < tCnt; ++t) {
            uint32_t a = vIds[idx[3*t]], b = vIds[idx[3*t+1]], c = vIds[idx[3*t+2]];
            if (a == b || b == c || c == a) continue;
            const ExactPt& va = pool[a]; const ExactPt& vb = pool[b]; const ExactPt& vc = pool[c];
            tris.push_back(a); tris.push_back(b); tris.push_back(c);
            float bx0 = (float)std::min({va.x, vb.x, vc.x}) - pad;
            float by0 = (float)std::min({va.y, vb.y, vc.y}) - pad;
            float bz0 = (float)std::min({va.z, vb.z, vc.z}) - pad;
            float bx1 = (float)std::max({va.x, vb.x, vc.x}) + pad;
            float by1 = (float)std::max({va.y, vb.y, vc.y}) + pad;
            float bz1 = (float)std::max({va.z, vb.z, vc.z}) + pad;
            boxes.push_back(bx0); boxes.push_back(by0); boxes.push_back(bz0);
            boxes.push_back(bx1); boxes.push_back(by1); boxes.push_back(bz1);
            if (bx0 < gx0) gx0 = bx0;
            if (by0 < gy0) gy0 = by0;
            if (bz0 < gz0) gz0 = bz0;
            if (bx1 > gx1) gx1 = bx1;
            if (by1 > gy1) gy1 = by1;
            if (bz1 > gz1) gz1 = bz1;
            deg[a + 1]++; deg[b + 1]++; deg[c + 1]++;
        }
        fullBox[0] = gx0; fullBox[1] = gy0; fullBox[2] = gz0;
        fullBox[3] = gx1; fullBox[4] = gy1; fullBox[5] = gz1;
        size_t nT = tris.size() / 3;
        adj.assign(nT * 3, -1);
        if (nT < 4) {
            isClosed = false;
            if (filterBox) bvh.buildFiltered(boxes, nT, filterBox);
            else bvh.build(boxes, nT);
            return;
        }
        for (size_t i = 1; i <= nVAll; ++i) deg[i] += deg[i - 1];
        uint32_t totE = deg[nVAll];
        std::vector<uint32_t> eTo(totE), eTri(totE);
        std::vector<uint32_t> cur = deg;
        for (size_t t = 0; t < nT; ++t) {
            uint32_t a = tris[3*t], b = tris[3*t+1], c = tris[3*t+2];
            uint32_t p0 = cur[a]++; eTo[p0] = b; eTri[p0] = (uint32_t)t;
            uint32_t p1 = cur[b]++; eTo[p1] = c; eTri[p1] = (uint32_t)t;
            uint32_t p2 = cur[c]++; eTo[p2] = a; eTri[p2] = (uint32_t)t;
        }
        bool closed = true;
        bool nonMan = false;
        for (size_t t = 0; t < nT; ++t) {
            uint32_t v0 = tris[3*t], v1 = tris[3*t+1], v2 = tris[3*t+2];
            uint32_t us[3] = {v0, v1, v2}, ws[3] = {v1, v2, v0};
            for (int e = 0; e < 3; ++e) {
                uint32_t u = us[e], w = ws[e];
                int revCnt = 0;
                int32_t revT = -1;
                uint32_t ws0 = deg[w], ws1 = deg[w + 1];
                for (uint32_t k = ws0; k < ws1; ++k) {
                    if (eTo[k] == u) { revCnt++; revT = (int32_t)eTri[k]; }
                }
                if (revCnt == 1) {
                    int fwdCnt = 0;
                    uint32_t us0 = deg[u], us1 = deg[u + 1];
                    for (uint32_t k = us0; k < us1; ++k) {
                        if (eTo[k] == w && ++fwdCnt > 1) break;
                    }
                    if (fwdCnt == 1) { adj[3*t + (size_t)e] = revT; continue; }
                    closed = false;
                    adj[3*t + (size_t)e] = -2;
                    nonMan = true;
                } else {
                    int fwdCnt = 0;
                    uint32_t us0 = deg[u], us1 = deg[u + 1];
                    for (uint32_t k = us0; k < us1; ++k) if (eTo[k] == w) fwdCnt++;
                    if (fwdCnt != revCnt) closed = false;
                    if (revCnt > 1 || fwdCnt > 1) { adj[3*t + (size_t)e] = -2; nonMan = true; }
                }
            }
        }
        isClosed = closed;
        hasNonManifold = nonMan;
        if (filterBox) bvh.buildFiltered(boxes, nT, filterBox);
        else bvh.build(boxes, nT);
    }
};

struct CoRefiner {
    struct Seg { uint32_t u, v, otherTri; };
    ExactPool& pool;
    SpatialBucketMap spatial;
    FlatHash64 lpiCache;
    double cellInv = 1024.0;
    std::vector<std::vector<Seg>> segsA, segsB;
    std::vector<std::pair<uint32_t, uint32_t>> coplanarPairs;

    CoRefiner(ExactPool& p, double sceneSpan) : pool(p) {
        double cellSize = std::max(sceneSpan * 1e-4, 1e-6);
        cellInv = 1.0 / cellSize;
        spatial.init(4096);
        lpiCache.init(4096);
    }

    static inline uint64_t hashLPIKey(uint32_t ip, uint32_t iq, uint32_t ir, uint32_t is, uint32_t it) {
        if (ip > iq) std::swap(ip, iq);
        uint32_t t[3] = {ir, is, it};
        if (t[0] > t[1]) std::swap(t[0], t[1]);
        if (t[1] > t[2]) std::swap(t[1], t[2]);
        if (t[0] > t[1]) std::swap(t[0], t[1]);
        return apexMix64(((uint64_t)ip << 32) | iq) ^ apexMix64(((uint64_t)t[0] << 32) | t[1]) ^ apexMix64((uint64_t)t[2] + 0x517cc1b727220a95ULL);
    }

    bool fastPtInTri2D(const ExactPt& pt, uint32_t t0, uint32_t t1, uint32_t t2, int uA, int vA, int& definite) const {
        const ExactPt& A = pool[t0]; const ExactPt& B = pool[t1]; const ExactPt& C = pool[t2];
        double ax = A.coord(uA), ay = A.coord(vA);
        double bx = B.coord(uA), by = B.coord(vA);
        double cx = C.coord(uA), cy = C.coord(vA);
        double px = pt.coord(uA), py = pt.coord(vA);
        double area = (ax - cx) * (by - cy) - (ay - cy) * (bx - cx);
        double sgn = area > 0.0 ? 1.0 : (area < 0.0 ? -1.0 : 0.0);
        if (sgn == 0.0) { definite = 0; return false; }
        double pad = (pt.err + 1e-11) * (std::fabs(ax-bx)+std::fabs(ay-by)+std::fabs(bx-cx)+std::fabs(by-cy)+std::fabs(cx-ax)+std::fabs(cy-ay)) * 16.0;
        double e0 = ((ax - px) * (by - py) - (ay - py) * (bx - px)) * sgn;
        if (e0 < -pad) { definite = -1; return false; }
        double e1 = ((bx - px) * (cy - py) - (by - py) * (cx - px)) * sgn;
        if (e1 < -pad) { definite = -1; return false; }
        double e2 = ((cx - px) * (ay - py) - (cy - py) * (ax - px)) * sgn;
        if (e2 < -pad) { definite = -1; return false; }
        if (e0 > pad && e1 > pad && e2 > pad) { definite = 1; return true; }
        definite = 0;
        return false;
    }

    uint32_t getOrInternLPI(uint32_t ip, uint32_t iq, uint32_t ir, uint32_t is, uint32_t it, const ExactPt& lpi) {
        uint64_t lk = hashLPIKey(ip, iq, ir, is, it);
        int32_t* f = lpiCache.find(lk);
        if (f) {
            const ExactPt& c = pool[(uint32_t)*f];
            if (c.kind == ExactPt::LPI) {
                uint32_t a0 = std::min(ip, iq), a1 = std::max(ip, iq);
                uint32_t c0 = std::min(c.refs[0], c.refs[1]), c1 = std::max(c.refs[0], c.refs[1]);
                if (a0 == c0 && a1 == c1) {
                    uint32_t t1[3] = {ir, is, it}, t2[3] = {c.refs[2], c.refs[3], c.refs[4]};
                    if (t1[0] > t1[1]) std::swap(t1[0], t1[1]);
                    if (t1[1] > t1[2]) std::swap(t1[1], t1[2]);
                    if (t1[0] > t1[1]) std::swap(t1[0], t1[1]);
                    if (t2[0] > t2[1]) std::swap(t2[0], t2[1]);
                    if (t2[1] > t2[2]) std::swap(t2[1], t2[2]);
                    if (t2[0] > t2[1]) std::swap(t2[0], t2[1]);
                    if (t1[0] == t2[0] && t1[1] == t2[1] && t1[2] == t2[2]) return (uint32_t)*f;
                }
            }
        }
        uint32_t pid = internPt(lpi);
        lpiCache.upsert(lk, (int32_t)pid) = (int32_t)pid;
        return pid;
    }

    uint32_t internPt(const ExactPt& cand) {
        int64_t bx = (int64_t)std::llround(cand.x * cellInv);
        int64_t by = (int64_t)std::llround(cand.y * cellInv);
        int64_t bz = (int64_t)std::llround(cand.z * cellInv);
        uint32_t tmpId = pool.push(cand);
        for (int dz = -1; dz <= 1; ++dz)
        for (int dy = -1; dy <= 1; ++dy)
        for (int dx = -1; dx <= 1; ++dx) {
            int32_t h = spatial.findHead(bx + dx, by + dy, bz + dz);
            while (h >= 0) {
                uint32_t cid = spatial.nodeVal[(size_t)h];
                if (pointEqIndirect(pool, cid, tmpId)) {
                    pool.pop();
                    return cid;
                }
                h = spatial.nodeNext[(size_t)h];
            }
        }
        spatial.push(bx, by, bz, tmpId);
        return tmpId;
    }

    static inline void dominantAxes(const ExactPool& pool, uint32_t i0, uint32_t i1, uint32_t i2, int& uA, int& vA) {
        const ExactPt& a = pool[i0]; const ExactPt& b = pool[i1]; const ExactPt& c = pool[i2];
        double ux = b.x - a.x, uy = b.y - a.y, uz = b.z - a.z;
        double vx = c.x - a.x, vy = c.y - a.y, vz = c.z - a.z;
        double nx = std::fabs(uy * vz - uz * vy);
        double ny = std::fabs(uz * vx - ux * vz);
        double nz = std::fabs(ux * vy - uy * vx);
        int drop = (nx >= ny && nx >= nz) ? 0 : ((ny >= nz) ? 1 : 2);
        uA = (drop == 0) ? 1 : 0;
        vA = (drop == 2) ? 1 : 2;
    }

    bool ptInTri2D(uint32_t pt, uint32_t t0, uint32_t t1, uint32_t t2, int uA, int vA) {
        int o = orient2dIndirect(pool, t0, t1, t2, uA, vA);
        if (o == 0) return false;
        int o0 = orient2dIndirect(pool, t0, t1, pt, uA, vA) * o;
        if (o0 < 0) return false;
        int o1 = orient2dIndirect(pool, t1, t2, pt, uA, vA) * o;
        if (o1 < 0) return false;
        int o2 = orient2dIndirect(pool, t2, t0, pt, uA, vA) * o;
        return o2 >= 0;
    }

    bool intersectPair(uint32_t tA, const uint32_t A[3], uint32_t tB, const uint32_t B[3]) {
        int sA[3], sB[3];
        for (int i = 0; i < 3; ++i) sA[i] = orient3dIndirect(pool, A[i], B[0], B[1], B[2]);
        if ((sA[0] > 0 && sA[1] > 0 && sA[2] > 0) || (sA[0] < 0 && sA[1] < 0 && sA[2] < 0)) return false;
        if (sA[0] == 0 && sA[1] == 0 && sA[2] == 0) {
            return intersectCoplanar(tA, A, tB, B);
        }
        for (int i = 0; i < 3; ++i) sB[i] = orient3dIndirect(pool, B[i], A[0], A[1], A[2]);
        if ((sB[0] > 0 && sB[1] > 0 && sB[2] > 0) || (sB[0] < 0 && sB[1] < 0 && sB[2] < 0)) return false;

        int uA, vA, uB, vB;
        dominantAxes(pool, A[0], A[1], A[2], uA, vA);
        dominantAxes(pool, B[0], B[1], B[2], uB, vB);

        uint32_t pts[6];
        int nPts = 0;
        auto addUnique = [&](uint32_t pid) {
            for (int k = 0; k < nPts; ++k) if (pointEqIndirect(pool, pts[k], pid)) return;
            if (nPts < 6) pts[nPts++] = pid;
        };

        for (int i = 0; i < 3; ++i) {
            if (sA[i] == 0 && ptInTri2D(A[i], B[0], B[1], B[2], uB, vB)) addUnique(A[i]);
            int j = (i + 1) % 3;
            if ((sA[i] > 0 && sA[j] < 0) || (sA[i] < 0 && sA[j] > 0)) {
                ExactPt lpi;
                if (makeLPI(pool, A[i], A[j], B[0], B[1], B[2], lpi)) {
                    int def = 0;
                    bool inFast = fastPtInTri2D(lpi, B[0], B[1], B[2], uB, vB, def);
                    if (def == -1) continue;
                    if (def == 1 && inFast) {
                        addUnique(getOrInternLPI(A[i], A[j], B[0], B[1], B[2], lpi));
                    } else {
                        uint32_t tmpId = pool.push(lpi);
                        bool inEx = ptInTri2D(tmpId, B[0], B[1], B[2], uB, vB);
                        pool.pop();
                        if (inEx) addUnique(getOrInternLPI(A[i], A[j], B[0], B[1], B[2], lpi));
                    }
                }
            }
        }
        for (int i = 0; i < 3; ++i) {
            if (sB[i] == 0 && ptInTri2D(B[i], A[0], A[1], A[2], uA, vA)) addUnique(B[i]);
            int j = (i + 1) % 3;
            if ((sB[i] > 0 && sB[j] < 0) || (sB[i] < 0 && sB[j] > 0)) {
                ExactPt lpi;
                if (makeLPI(pool, B[i], B[j], A[0], A[1], A[2], lpi)) {
                    int def = 0;
                    bool inFast = fastPtInTri2D(lpi, A[0], A[1], A[2], uA, vA, def);
                    if (def == -1) continue;
                    if (def == 1 && inFast) {
                        addUnique(getOrInternLPI(B[i], B[j], A[0], A[1], A[2], lpi));
                    } else {
                        uint32_t tmpId = pool.push(lpi);
                        bool inEx = ptInTri2D(tmpId, A[0], A[1], A[2], uA, vA);
                        pool.pop();
                        if (inEx) addUnique(getOrInternLPI(B[i], B[j], A[0], A[1], A[2], lpi));
                    }
                }
            }
        }
        if (nPts < 2) return false;
        if (nPts > 2) {
            int ax = 0;
            double spX = 0, spY = 0, spZ = 0;
            double x0 = 1e30, x1 = -1e30, y0 = 1e30, y1 = -1e30, z0 = 1e30, z1 = -1e30;
            for (int k = 0; k < nPts; ++k) {
                const ExactPt& p = pool[pts[k]];
                if (p.x < x0) x0 = p.x;
                if (p.x > x1) x1 = p.x;
                if (p.y < y0) y0 = p.y;
                if (p.y > y1) y1 = p.y;
                if (p.z < z0) z0 = p.z;
                if (p.z > z1) z1 = p.z;
            }
            spX = x1 - x0; spY = y1 - y0; spZ = z1 - z0;
            ax = (spX >= spY && spX >= spZ) ? 0 : ((spY >= spZ) ? 1 : 2);
            uint32_t pMin = pts[0], pMax = pts[0];
            for (int k = 1; k < nPts; ++k) {
                if (pool[pts[k]].coord(ax) < pool[pMin].coord(ax)) pMin = pts[k];
                if (pool[pts[k]].coord(ax) > pool[pMax].coord(ax)) pMax = pts[k];
            }
            pts[0] = pMin; pts[1] = pMax;
        }
        uint32_t u = std::min(pts[0], pts[1]), v = std::max(pts[0], pts[1]);
        if (u == v) return false;
        segsA[tA].push_back({u, v, tB});
        segsB[tB].push_back({u, v, tA});
        return true;
    }

    bool intersectCoplanar(uint32_t tA, const uint32_t A[3], uint32_t tB, const uint32_t B[3]) {
        int uA, vA;
        dominantAxes(pool, A[0], A[1], A[2], uA, vA);
        bool overlap = false;
        for (int i = 0; i < 3; ++i) {
            if (ptInTri2D(A[i], B[0], B[1], B[2], uA, vA)) overlap = true;
            if (ptInTri2D(B[i], A[0], A[1], A[2], uA, vA)) overlap = true;
        }
        auto segCross2D = [&](uint32_t a0, uint32_t a1, uint32_t b0, uint32_t b1) -> bool {
            int o1 = orient2dIndirect(pool, a0, a1, b0, uA, vA);
            int o2 = orient2dIndirect(pool, a0, a1, b1, uA, vA);
            int o3 = orient2dIndirect(pool, b0, b1, a0, uA, vA);
            int o4 = orient2dIndirect(pool, b0, b1, a1, uA, vA);
            return ((o1 > 0 && o2 < 0) || (o1 < 0 && o2 > 0)) && ((o3 > 0 && o4 < 0) || (o3 < 0 && o4 > 0));
        };
        if (!overlap) {
            for (int ea = 0; ea < 3 && !overlap; ++ea)
            for (int eb = 0; eb < 3 && !overlap; ++eb) {
                if (segCross2D(A[ea], A[(ea+1)%3], B[eb], B[(eb+1)%3])) overlap = true;
            }
        }
        if (!overlap) return false;
        coplanarPairs.push_back({tA, tB});
        for (int e = 0; e < 3; ++e) {
            uint32_t bu = std::min(B[e], B[(e+1)%3]), bv = std::max(B[e], B[(e+1)%3]);
            uint32_t au = std::min(A[e], A[(e+1)%3]), av = std::max(A[e], A[(e+1)%3]);
            segsA[tA].push_back({bu, bv, tB});
            segsB[tB].push_back({au, av, tA});
        }
        return true;
    }

    void run(const FlatMesh& mA, const FlatMesh& mB, const std::vector<std::pair<uint32_t, uint32_t>>& pairs) {
        segsA.assign(mA.triCount(), {});
        segsB.assign(mB.triCount(), {});
        coplanarPairs.clear();
        std::vector<uint8_t> indexed(pool.size(), 0);
        auto indexVert = [&](uint32_t vid) {
            if (indexed[vid]) return;
            indexed[vid] = 1;
            int64_t bx = (int64_t)std::llround(pool[vid].x * cellInv);
            int64_t by = (int64_t)std::llround(pool[vid].y * cellInv);
            int64_t bz = (int64_t)std::llround(pool[vid].z * cellInv);
            spatial.push(bx, by, bz, vid);
        };
        for (const auto& pr : pairs) {
            uint32_t tA = pr.first, tB = pr.second;
            indexVert(mA.tris[3*tA]); indexVert(mA.tris[3*tA+1]); indexVert(mA.tris[3*tA+2]);
            indexVert(mB.tris[3*tB]); indexVert(mB.tris[3*tB+1]); indexVert(mB.tris[3*tB+2]);
        }
        for (const auto& pr : pairs) {
            uint32_t tA = pr.first, tB = pr.second;
            uint32_t A[3] = {mA.tris[3*tA], mA.tris[3*tA+1], mA.tris[3*tA+2]};
            uint32_t B[3] = {mB.tris[3*tB], mB.tris[3*tB+1], mB.tris[3*tB+2]};
            intersectPair(tA, A, tB, B);
        }
    }
};

}

namespace qorcut_apex {

struct ApexOutMesh {
    std::vector<float> pos;
    std::vector<float> uv;
    std::vector<uint32_t> idx;
    std::vector<uint16_t> mat;

    void clear() {
        std::vector<float>().swap(pos);
        std::vector<float>().swap(uv);
        std::vector<uint32_t>().swap(idx);
        std::vector<uint16_t>().swap(mat);
    }
};

struct LocalTri2D {
    struct Tri {
        uint32_t v[3];
        bool alive = true;
    };

    static inline bool segProperCross2D(ExactPool& pool, uint32_t a0, uint32_t a1, uint32_t b0, uint32_t b1, int uA, int vA) {
        if (a0 == b0 || a0 == b1 || a1 == b0 || a1 == b1) return false;
        const ExactPt& pa = pool[a0]; const ExactPt& pb = pool[a1];
        const ExactPt& pc = pool[b0]; const ExactPt& pd = pool[b1];
        double ax = pa.coord(uA), ay = pa.coord(vA), bx = pb.coord(uA), by = pb.coord(vA);
        double cx = pc.coord(uA), cy = pc.coord(vA), dx = pd.coord(uA), dy = pd.coord(vA);
        double pad = (pa.err + pb.err + pc.err + pd.err + 1e-9) * 8.0;
        if (std::max(ax, bx) + pad < std::min(cx, dx) || std::max(cx, dx) + pad < std::min(ax, bx) ||
            std::max(ay, by) + pad < std::min(cy, dy) || std::max(cy, dy) + pad < std::min(ay, by)) return false;
        int o1 = orient2dIndirect(pool, a0, a1, b0, uA, vA);
        int o2 = orient2dIndirect(pool, a0, a1, b1, uA, vA);
        if (!((o1 > 0 && o2 < 0) || (o1 < 0 && o2 > 0))) return false;
        int o3 = orient2dIndirect(pool, b0, b1, a0, uA, vA);
        int o4 = orient2dIndirect(pool, b0, b1, a1, uA, vA);
        return (o3 > 0 && o4 < 0) || (o3 < 0 && o4 > 0);
    }

    static inline bool ptOnSegStrict2D(ExactPool& pool, uint32_t p, uint32_t s0, uint32_t s1, int uA, int vA) {
        if (p == s0 || p == s1) return false;
        const ExactPt& pp = pool[p]; const ExactPt& pa = pool[s0]; const ExactPt& pb = pool[s1];
        double px = pp.coord(uA), py = pp.coord(vA);
        double pax = pa.coord(uA), pay = pa.coord(vA), pbx = pb.coord(uA), pby = pb.coord(vA);
        double pad = (pp.err + pa.err + pb.err + 1e-9) * 8.0;
        if (px + pad < std::min(pax, pbx) || px - pad > std::max(pax, pbx) ||
            py + pad < std::min(pay, pby) || py - pad > std::max(pay, pby)) return false;
        if (orient2dIndirect(pool, s0, s1, p, uA, vA) != 0) return false;
        const ExactPt& P = pool[p]; const ExactPt& A = pool[s0]; const ExactPt& B = pool[s1];
        double dx = B.coord(uA) - A.coord(uA), dy = B.coord(vA) - A.coord(vA);
        int ax = (std::fabs(dx) >= std::fabs(dy)) ? uA : vA;
        double a = A.coord(ax), b = B.coord(ax), c = P.coord(ax);
        if (a > b) std::swap(a, b);
        return c > a - 1e-12 && c < b + 1e-12;
    }

    static inline uint64_t edgeKey(uint32_t a, uint32_t b) {
        return ((uint64_t)std::min(a, b) << 32) | std::max(a, b);
    }

    static void earClipPoly(ExactPool& pool, std::vector<uint32_t>& poly, int uA, int vA, std::vector<Tri>& outTris) {
        int guard = (int)poly.size() * (int)poly.size() + 8;
        while (poly.size() > 3 && guard-- > 0) {
            size_t n = poly.size();
            bool clipped = false;
            for (size_t i = 0; i < n; ++i) {
                uint32_t prev = poly[(i + n - 1) % n];
                uint32_t curr = poly[i];
                uint32_t next = poly[(i + 1) % n];
                if (orient2dIndirect(pool, prev, curr, next, uA, vA) <= 0) continue;
                bool empty = true;
                for (size_t j = 0; j < n; ++j) {
                    uint32_t p = poly[j];
                    if (p == prev || p == curr || p == next) continue;
                    int o0 = orient2dIndirect(pool, prev, curr, p, uA, vA);
                    int o1 = orient2dIndirect(pool, curr, next, p, uA, vA);
                    int o2 = orient2dIndirect(pool, next, prev, p, uA, vA);
                    if (o0 >= 0 && o1 >= 0 && o2 >= 0) { empty = false; break; }
                }
                if (empty) {
                    outTris.push_back({{prev, curr, next}, true});
                    poly.erase(poly.begin() + (std::ptrdiff_t)i);
                    clipped = true;
                    break;
                }
            }
            if (!clipped) {
                for (size_t i = 0; i < n; ++i) {
                    uint32_t prev = poly[(i + n - 1) % n], curr = poly[i], next = poly[(i + 1) % n];
                    if (orient2dIndirect(pool, prev, curr, next, uA, vA) == 0) {
                        poly.erase(poly.begin() + (std::ptrdiff_t)i);
                        clipped = true;
                        break;
                    }
                }
                if (!clipped) break;
            }
        }
        if (poly.size() == 3 && orient2dIndirect(pool, poly[0], poly[1], poly[2], uA, vA) > 0) {
            outTris.push_back({{poly[0], poly[1], poly[2]}, true});
        }
    }

    static void triangulate(ExactPool& pool, CoRefiner& cr,
                            const uint32_t baseV[3],
                            const std::vector<CoRefiner::Seg>& rawSegs,
                            const std::vector<uint32_t>& extraVerts,
                            const std::vector<uint32_t>& otherMeshTris,
                            std::vector<uint32_t>& outSubTris,
                            std::vector<uint64_t>* outSeamKeys = nullptr) {
        outSubTris.clear();
        int uA, vA;
        CoRefiner::dominantAxes(pool, baseV[0], baseV[1], baseV[2], uA, vA);
        int baseSign = orient2dIndirect(pool, baseV[0], baseV[1], baseV[2], uA, vA);
        if (baseSign == 0) return;
        if (baseSign < 0) { std::swap(uA, vA); }

        std::vector<CoRefiner::Seg> segs = rawSegs;
        for (size_t i = 0; i < segs.size(); ++i) {
            if (segs[i].u == segs[i].v) { segs.erase(segs.begin() + (std::ptrdiff_t)i); --i; continue; }
            if (segs[i].u > segs[i].v) std::swap(segs[i].u, segs[i].v);
        }

        for (size_t i = 0; i < segs.size() && segs.size() < 4096; ++i) {
            for (size_t j = i + 1; j < segs.size() && segs.size() < 4096; ++j) {
                if (!segProperCross2D(pool, segs[i].u, segs[i].v, segs[j].u, segs[j].v, uA, vA)) continue;
                ExactPt xpt;
                bool ok = false;
                uint32_t o1 = segs[i].otherTri, o2 = segs[j].otherTri;
                if (o1 != UINT32_MAX && o2 != UINT32_MAX && o1 != o2 &&
                    (size_t)o1 * 3 + 2 < otherMeshTris.size() && (size_t)o2 * 3 + 2 < otherMeshTris.size()) {
                    ok = makeTPI(pool,
                                 baseV[0], baseV[1], baseV[2],
                                 otherMeshTris[3*o1], otherMeshTris[3*o1+1], otherMeshTris[3*o1+2],
                                 otherMeshTris[3*o2], otherMeshTris[3*o2+1], otherMeshTris[3*o2+2],
                                 xpt);
                }
                if (!ok) {
                    const ExactPt& a0 = pool[segs[i].u]; const ExactPt& a1 = pool[segs[i].v];
                    const ExactPt& b0 = pool[segs[j].u]; const ExactPt& b1 = pool[segs[j].v];
                    double dax = a1.coord(uA) - a0.coord(uA), day = a1.coord(vA) - a0.coord(vA);
                    double dbx = b1.coord(uA) - b0.coord(uA), dby = b1.coord(vA) - b0.coord(vA);
                    double den = dax * dby - day * dbx;
                    if (std::fabs(den) > 1e-24) {
                        double t = ((b0.coord(uA) - a0.coord(uA)) * dby - (b0.coord(vA) - a0.coord(vA)) * dbx) / den;
                        xpt = ExactPt::fromExplicit(a0.x + t * (a1.x - a0.x), a0.y + t * (a1.y - a0.y), a0.z + t * (a1.z - a0.z));
                        ok = true;
                    }
                }
                if (!ok) continue;
                uint32_t xid = cr.internPt(xpt);
                if (xid == segs[i].u || xid == segs[i].v || xid == segs[j].u || xid == segs[j].v) continue;
                uint32_t iu = segs[i].u, iv = segs[i].v, io = segs[i].otherTri;
                uint32_t ju = segs[j].u, jv = segs[j].v, jo = segs[j].otherTri;
                segs[i] = {std::min(iu, xid), std::max(iu, xid), io};
                segs[j] = {std::min(ju, xid), std::max(ju, xid), jo};
                segs.push_back({std::min(xid, iv), std::max(xid, iv), io});
                segs.push_back({std::min(xid, jv), std::max(xid, jv), jo});
            }
        }

        std::vector<uint32_t> pts;
        pts.reserve(segs.size() * 2 + extraVerts.size() + 3);
        auto pushPt = [&](uint32_t pid) {
            if (pid == baseV[0] || pid == baseV[1] || pid == baseV[2]) return;
            for (uint32_t q : pts) if (q == pid) return;
            int o0 = orient2dIndirect(pool, baseV[0], baseV[1], pid, uA, vA);
            int o1 = orient2dIndirect(pool, baseV[1], baseV[2], pid, uA, vA);
            int o2 = orient2dIndirect(pool, baseV[2], baseV[0], pid, uA, vA);
            if (o0 >= 0 && o1 >= 0 && o2 >= 0) pts.push_back(pid);
        };
        for (const auto& s : segs) { pushPt(s.u); pushPt(s.v); }
        for (uint32_t v : extraVerts) pushPt(v);

        for (size_t i = 0; i < segs.size() && segs.size() < 8192; ++i) {
            for (uint32_t p : pts) {
                if (ptOnSegStrict2D(pool, p, segs[i].u, segs[i].v, uA, vA)) {
                    uint32_t su = segs[i].u, sv = segs[i].v, so = segs[i].otherTri;
                    segs[i] = {std::min(su, p), std::max(su, p), so};
                    segs.push_back({std::min(p, sv), std::max(p, sv), so});
                    --i;
                    break;
                }
            }
        }

        std::vector<Tri> tris;
        tris.reserve(pts.size() * 3 + 8);
        tris.push_back({{baseV[0], baseV[1], baseV[2]}, true});

        for (uint32_t p : pts) {
            bool onEdge = false;
            uint32_t ea = 0, eb = 0;
            size_t hitT = SIZE_MAX;
            const ExactPt& pp = pool[p];
            double ppx = pp.coord(uA), ppy = pp.coord(vA);
            for (size_t ti = 0; ti < tris.size(); ++ti) {
                if (!tris[ti].alive) continue;
                uint32_t a = tris[ti].v[0], b = tris[ti].v[1], c = tris[ti].v[2];
                if (p == a || p == b || p == c) { hitT = SIZE_MAX; onEdge = false; break; }
                const ExactPt& pa = pool[a]; const ExactPt& pb = pool[b]; const ExactPt& pc = pool[c];
                double pad = (pp.err + pa.err + pb.err + pc.err + 1e-9) * 8.0;
                double ax = pa.coord(uA), bx = pb.coord(uA), cx = pc.coord(uA);
                if (ppx + pad < std::min({ax, bx, cx}) || ppx - pad > std::max({ax, bx, cx})) continue;
                double ay = pa.coord(vA), by = pb.coord(vA), cy = pc.coord(vA);
                if (ppy + pad < std::min({ay, by, cy}) || ppy - pad > std::max({ay, by, cy})) continue;
                int o0 = orient2dIndirect(pool, a, b, p, uA, vA);
                if (o0 < 0) continue;
                int o1 = orient2dIndirect(pool, b, c, p, uA, vA);
                if (o1 < 0) continue;
                int o2 = orient2dIndirect(pool, c, a, p, uA, vA);
                if (o2 < 0) continue;
                hitT = ti;
                if (o0 == 0) { onEdge = true; ea = a; eb = b; }
                else if (o1 == 0) { onEdge = true; ea = b; eb = c; }
                else if (o2 == 0) { onEdge = true; ea = c; eb = a; }
                break;
            }
            if (hitT == SIZE_MAX) continue;
            if (!onEdge) {
                Tri t = tris[hitT];
                tris[hitT].alive = false;
                tris.push_back({{t.v[0], t.v[1], p}, true});
                tris.push_back({{t.v[1], t.v[2], p}, true});
                tris.push_back({{t.v[2], t.v[0], p}, true});
            } else {
                size_t curSz = tris.size();
                for (size_t ti = 0; ti < curSz; ++ti) {
                    if (!tris[ti].alive) continue;
                    for (int e = 0; e < 3; ++e) {
                        uint32_t u = tris[ti].v[e], v = tris[ti].v[(e+1)%3], w = tris[ti].v[(e+2)%3];
                        if ((u == ea && v == eb) || (u == eb && v == ea)) {
                            tris[ti].alive = false;
                            tris.push_back({{u, p, w}, true});
                            tris.push_back({{p, v, w}, true});
                            break;
                        }
                    }
                }
            }
        }

        FlatHash64 constrained;
        constrained.init(segs.size() * 2 + 16);
        std::vector<uint64_t> qEdges;
        qEdges.reserve(32);
        FlatHash64 seen;
        seen.init(tris.size() * 2 + 32);
        for (const auto& s : segs) {
            uint32_t su = s.u, sv = s.v;
            if (su == sv) continue;
            uint64_t ck = edgeKey(su, sv);
            if (outSeamKeys) outSeamKeys->push_back(ck);
            if (constrained.find(ck) != nullptr) continue;
            qEdges.clear();
            bool exists = false;
            {
                seen.clear();
                for (size_t ti = 0; ti < tris.size(); ++ti) {
                    if (!tris[ti].alive) continue;
                    for (int e = 0; e < 3; ++e) {
                        uint32_t a = tris[ti].v[e], b = tris[ti].v[(e+1)%3];
                        uint64_t ek = edgeKey(a, b);
                        if (ek == ck) { exists = true; break; }
                        if (seen.find(ek) != nullptr) continue;
                        seen.upsert(ek, 1) = 1;
                        if (constrained.find(ek) == nullptr && segProperCross2D(pool, su, sv, a, b, uA, vA)) {
                            qEdges.push_back(ek);
                        }
                    }
                    if (exists) break;
                }
            }
            size_t qHead = 0;
            int guard = (int)qEdges.size() * 16 + 64;
            while (!exists && qHead < qEdges.size() && guard-- > 0) {
                uint64_t ek = qEdges[qHead++];
                uint32_t ea = (uint32_t)(ek >> 32), eb = (uint32_t)(ek & 0xFFFFFFFFULL);
                if (!segProperCross2D(pool, su, sv, ea, eb, uA, vA)) continue;
                size_t t1 = SIZE_MAX, t2 = SIZE_MAX;
                int e1 = -1, e2 = -1;
                for (size_t ti = 0; ti < tris.size(); ++ti) {
                    if (!tris[ti].alive) continue;
                    for (int e = 0; e < 3; ++e) {
                        if (edgeKey(tris[ti].v[e], tris[ti].v[(e+1)%3]) == ek) {
                            if (t1 == SIZE_MAX) { t1 = ti; e1 = e; }
                            else { t2 = ti; e2 = e; break; }
                        }
                    }
                    if (t2 != SIZE_MAX) break;
                }
                if (t2 == SIZE_MAX) continue;
                uint32_t a = tris[t1].v[e1], b = tris[t1].v[(e1+1)%3], c = tris[t1].v[(e1+2)%3];
                uint32_t d = tris[t2].v[(e2+2)%3];
                if (orient2dIndirect(pool, c, d, a, uA, vA) * orient2dIndirect(pool, c, d, b, uA, vA) < 0 &&
                    orient2dIndirect(pool, a, b, c, uA, vA) * orient2dIndirect(pool, a, b, d, uA, vA) < 0) {
                    tris[t1].v[0] = a; tris[t1].v[1] = d; tris[t1].v[2] = c;
                    tris[t2].v[0] = d; tris[t2].v[1] = b; tris[t2].v[2] = c;
                    if (orient2dIndirect(pool, tris[t1].v[0], tris[t1].v[1], tris[t1].v[2], uA, vA) < 0) std::swap(tris[t1].v[1], tris[t1].v[2]);
                    if (orient2dIndirect(pool, tris[t2].v[0], tris[t2].v[1], tris[t2].v[2], uA, vA) < 0) std::swap(tris[t2].v[1], tris[t2].v[2]);
                    uint64_t newK = edgeKey(c, d);
                    if (newK == ck) { exists = true; break; }
                    if (segProperCross2D(pool, su, sv, c, d, uA, vA)) qEdges.push_back(newK);
                } else {
                    qEdges.push_back(ek);
                }
            }
            constrained.upsert(ck, 1) = 1;
        }

        if (tris.size() <= 128) {
            FlatHash64 eMap;
            std::vector<uint8_t> touched;
            for (int pass = 0; pass < 2; ++pass) {
                bool flipped = false;
                eMap.init(tris.size() * 3 + 16);
                touched.assign(tris.size(), 0);
                for (size_t ti = 0; ti < tris.size(); ++ti) {
                    if (!tris[ti].alive || touched[ti]) continue;
                    for (int e = 0; e < 3; ++e) {
                        if (touched[ti]) break;
                        uint32_t a = tris[ti].v[e], b = tris[ti].v[(e+1)%3];
                        uint64_t ek = edgeKey(a, b);
                        if (constrained.find(ek) != nullptr) continue;
                        int32_t& slot = eMap.upsert(ek, -1);
                        if (slot == -1) {
                            slot = (int32_t)(ti * 3 + (size_t)e);
                        } else if (slot >= 0) {
                            size_t tj = (size_t)(slot / 3);
                            int ej = slot % 3;
                            slot = -2;
                            if (!tris[tj].alive || touched[tj]) continue;
                            uint32_t c = tris[ti].v[(e+2)%3];
                            uint32_t d = tris[tj].v[(ej+2)%3];
                            if (c == d) continue;
                            const ExactPt& pa = pool[a]; const ExactPt& pb = pool[b];
                            const ExactPt& pc = pool[c]; const ExactPt& pd = pool[d];
                            double adx = pa.coord(uA) - pd.coord(uA), ady = pa.coord(vA) - pd.coord(vA);
                            double bdx = pb.coord(uA) - pd.coord(uA), bdy = pb.coord(vA) - pd.coord(vA);
                            double cdx = pc.coord(uA) - pd.coord(uA), cdy = pc.coord(vA) - pd.coord(vA);
                            double ab = adx*bdy - bdx*ady, bc = bdx*cdy - cdx*bdy, ca = cdx*ady - adx*cdy;
                            double al = adx*adx + ady*ady, bl = bdx*bdx + bdy*bdy, cl = cdx*cdx + cdy*cdy;
                            double det = al*bc + bl*ca + cl*ab;
                            double errB = (std::fabs(al*bc) + std::fabs(bl*ca) + std::fabs(cl*ab)) * 1e-6 + 1e-12;
                            if (det > errB &&
                                orient2dIndirect(pool, c, d, a, uA, vA) * orient2dIndirect(pool, c, d, b, uA, vA) < 0 &&
                                orient2dIndirect(pool, a, b, c, uA, vA) * orient2dIndirect(pool, a, b, d, uA, vA) < 0) {
                                tris[ti].v[0] = a; tris[ti].v[1] = d; tris[ti].v[2] = c;
                                tris[tj].v[0] = d; tris[tj].v[1] = b; tris[tj].v[2] = c;
                                if (orient2dIndirect(pool, tris[ti].v[0], tris[ti].v[1], tris[ti].v[2], uA, vA) < 0) std::swap(tris[ti].v[1], tris[ti].v[2]);
                                if (orient2dIndirect(pool, tris[tj].v[0], tris[tj].v[1], tris[tj].v[2], uA, vA) < 0) std::swap(tris[tj].v[1], tris[tj].v[2]);
                                touched[ti] = 1;
                                touched[tj] = 1;
                                flipped = true;
                            }
                        }
                    }
                }
                if (!flipped) break;
            }
        }

        for (const auto& t : tris) {
            if (!t.alive) continue;
            if (t.v[0] == t.v[1] || t.v[1] == t.v[2] || t.v[2] == t.v[0]) continue;
            outSubTris.push_back(t.v[0]); outSubTris.push_back(t.v[1]); outSubTris.push_back(t.v[2]);
        }
    }
};

struct ApexBoolean {
    static bool isPointInsideFast(const FlatMesh& m, const ExactPool& pool, double px, double py, double pz) {
        size_t nT = m.triCount();
        if (nT < 4) return false;
        const float* fb = m.fullBox;
        if (px < (double)fb[0] - 1e-3 || px > (double)fb[3] + 1e-3 ||
            py < (double)fb[1] - 1e-3 || py > (double)fb[4] + 1e-3 ||
            pz < (double)fb[2] - 1e-3 || pz > (double)fb[5] + 1e-3) return false;
        auto castAxisX = [&](bool& ambig) -> int {
            ambig = false;
            int hits = 0;
            const float fpx = (float)px, fpy = (float)py, fpz = (float)pz;
            const float* bx = m.boxes.data();
            for (size_t t = 0; t < nT; ++t) {
                const float* b = bx + t * 6;
                if (fpy < b[1] || fpy > b[4] || fpz < b[2] || fpz > b[5] || b[3] < fpx) continue;
                const ExactPt& v0 = pool[m.tris[3*t]];
                const ExactPt& v1 = pool[m.tris[3*t+1]];
                const ExactPt& v2 = pool[m.tris[3*t+2]];
                double y0 = v0.y - py, z0 = v0.z - pz;
                double y1 = v1.y - py, z1 = v1.z - pz;
                double y2 = v2.y - py, z2 = v2.z - pz;
                double d0 = y1 * z2 - z1 * y2;
                double d1 = y2 * z0 - z2 * y0;
                double d2 = y0 * z1 - z0 * y1;
                double area = d0 + d1 + d2;
                if (std::fabs(area) < 1e-14) { ambig = true; continue; }
                if (area > 0.0) {
                    if (d0 < -1e-12 || d1 < -1e-12 || d2 < -1e-12) continue;
                    if (d0 < 1e-9 || d1 < 1e-9 || d2 < 1e-9) ambig = true;
                } else {
                    if (d0 > 1e-12 || d1 > 1e-12 || d2 > 1e-12) continue;
                    if (d0 > -1e-9 || d1 > -1e-9 || d2 > -1e-9) ambig = true;
                }
                double invA = 1.0 / area;
                double hx = (d0 * v0.x + d1 * v1.x + d2 * v2.x) * invA;
                if (hx > px + 1e-9) hits++;
                else if (hx >= px - 1e-9) ambig = true;
            }
            return hits & 1;
        };
        bool amb0 = false;
        int r0 = castAxisX(amb0);
        if (!amb0) return r0 != 0;
        auto castDir = [&](double dx, double dy, double dz, bool& ambig) -> int {
            ambig = false;
            int hits = 0;
            for (size_t t = 0; t < nT; ++t) {
                const ExactPt& v0 = pool[m.tris[3*t]];
                const ExactPt& v1 = pool[m.tris[3*t+1]];
                const ExactPt& v2 = pool[m.tris[3*t+2]];
                double e1x = v1.x - v0.x, e1y = v1.y - v0.y, e1z = v1.z - v0.z;
                double e2x = v2.x - v0.x, e2y = v2.y - v0.y, e2z = v2.z - v0.z;
                double hx = dy * e2z - dz * e2y, hy = dz * e2x - dx * e2z, hz = dx * e2y - dy * e2x;
                double a = e1x * hx + e1y * hy + e1z * hz;
                if (std::fabs(a) < 1e-14) continue;
                double f = 1.0 / a;
                double sx = px - v0.x, sy = py - v0.y, sz = pz - v0.z;
                double u = f * (sx * hx + sy * hy + sz * hz);
                if (u < 0.0 || u > 1.0) continue;
                double qx = sy * e1z - sz * e1y, qy = sz * e1x - sx * e1z, qz = sx * e1y - sy * e1x;
                double v = f * (dx * qx + dy * qy + dz * qz);
                if (v < 0.0 || u + v > 1.0) continue;
                double rt = f * (e2x * qx + e2y * qy + e2z * qz);
                if (rt <= 1e-9) continue;
                if (u < 1e-4 || v < 1e-4 || u + v > 1.0 - 1e-4) ambig = true;
                hits++;
            }
            return hits & 1;
        };
        bool a1 = false, a2 = false;
        int r1 = castDir(0.996194698, 0.071392411, 0.050182931, a1);
        if (!a1) return r1 != 0;
        int r2 = castDir(-0.713924113, 0.631928371, 0.301928371, a2);
        if (!a2 && r1 == r2) return r1 != 0;
        bool a3 = false;
        int r3 = castDir(0.291837461, -0.819283741, 0.493827161, a3);
        return (r0 + r1 + r2 + r3) >= 2;
    }

    static bool isPointInsideQBVH4(const FlatMesh& m, const ExactPool& pool, double px, double py, double pz) {
        if (m.bvh.nodes.empty()) return false;
        const float* rb = m.bvh.rootBox;
        if (px < rb[0] - 1e-3 || px > rb[3] + 1e-3 || py < rb[1] - 1e-3 || py > rb[4] + 1e-3 || pz < rb[2] - 1e-3 || pz > rb[5] + 1e-3) return false;
        auto castRay = [&](double dx, double dy, double dz, bool& ambig) -> int {
            ambig = false;
            int hits = 0;
            double invX = 1.0 / dx, invY = 1.0 / dy, invZ = 1.0 / dz;
            int32_t st[128];
            int sp = 0;
            st[sp++] = 0;
            while (sp > 0) {
                const QBVH4::Node& nd = m.bvh.nodes[st[--sp]];
                for (int k = 0; k < 4; ++k) {
                    int32_t ch = nd.child[k];
                    if (ch == -2) continue;
                    double tx0 = ((double)nd.minX[k] - px) * invX, tx1 = ((double)nd.maxX[k] - px) * invX;
                    double tmin = tx0 < tx1 ? tx0 : tx1, tmax = tx0 > tx1 ? tx0 : tx1;
                    if (tmax < -1e-5) continue;
                    double ty0 = ((double)nd.minY[k] - py) * invY, ty1 = ((double)nd.maxY[k] - py) * invY;
                    double tymin = ty0 < ty1 ? ty0 : ty1, tymax = ty0 > ty1 ? ty0 : ty1;
                    if (tmin > tymax + 1e-5 || tymin > tmax + 1e-5) continue;
                    if (tymin > tmin) tmin = tymin;
                    if (tymax < tmax) tmax = tymax;
                    double tz0 = ((double)nd.minZ[k] - pz) * invZ, tz1 = ((double)nd.maxZ[k] - pz) * invZ;
                    double tzmin = tz0 < tz1 ? tz0 : tz1, tzmax = tz0 > tz1 ? tz0 : tz1;
                    if (tmin > tzmax + 1e-5 || tzmin > tmax + 1e-5 || tzmax < -1e-5) continue;
                    if (ch == -1) {
                        uint32_t s = nd.leafStart[k], en = s + nd.leafCount[k];
                        for (uint32_t i = s; i < en; ++i) {
                            uint32_t t = m.bvh.order[i];
                            const ExactPt& v0 = pool[m.tris[3*t]];
                            const ExactPt& v1 = pool[m.tris[3*t+1]];
                            const ExactPt& v2 = pool[m.tris[3*t+2]];
                            double e1x = v1.x - v0.x, e1y = v1.y - v0.y, e1z = v1.z - v0.z;
                            double e2x = v2.x - v0.x, e2y = v2.y - v0.y, e2z = v2.z - v0.z;
                            double hx = dy * e2z - dz * e2y, hy = dz * e2x - dx * e2z, hz = dx * e2y - dy * e2x;
                            double a = e1x * hx + e1y * hy + e1z * hz;
                            if (std::fabs(a) < 1e-14) continue;
                            double f = 1.0 / a;
                            double sx = px - v0.x, sy = py - v0.y, sz = pz - v0.z;
                            double u = f * (sx * hx + sy * hy + sz * hz);
                            if (u < 0.0 || u > 1.0) continue;
                            double qx = sy * e1z - sz * e1y, qy = sz * e1x - sx * e1z, qz = sx * e1y - sy * e1x;
                            double v = f * (dx * qx + dy * qy + dz * qz);
                            if (v < 0.0 || u + v > 1.0) continue;
                            double rt = f * (e2x * qx + e2y * qy + e2z * qz);
                            if (rt <= 1e-9) continue;
                            if (u < 1e-4 || v < 1e-4 || u + v > 1.0 - 1e-4) ambig = true;
                            hits++;
                        }
                    } else {
                        st[sp++] = ch;
                    }
                }
            }
            return hits & 1;
        };
        bool amb0 = false;
        int r0 = castRay(0.996194698, 0.071392411, 0.050182931, amb0);
        if (!amb0) return r0 != 0;
        bool amb1 = false, amb2 = false;
        int r1 = castRay(-0.713924113, 0.631928371, 0.301928371, amb1);
        int r2 = castRay(0.291837461, -0.819283741, 0.493827161, amb2);
        if (!amb1 && !amb2 && r1 == r2) return r1 != 0;
        bool amb3 = false, amb4 = false;
        int r3 = castRay(-0.412839172, -0.371829311, 0.831294711, amb3);
        int r4 = castRay(0.581927311, 0.719283711, -0.379182731, amb4);
        return (r0 + r1 + r2 + r3 + r4) >= 3;
    }

    static double windingNumberExact(const FlatMesh& m, const ExactPool& pool, double px, double py, double pz) {
        double omega = 0.0;
        size_t nT = m.triCount();
        for (size_t t = 0; t < nT; ++t) {
            const ExactPt& v0 = pool[m.tris[3*t]];
            const ExactPt& v1 = pool[m.tris[3*t+1]];
            const ExactPt& v2 = pool[m.tris[3*t+2]];
            double ax = v0.x - px, ay = v0.y - py, az = v0.z - pz;
            double bx = v1.x - px, by = v1.y - py, bz = v1.z - pz;
            double cx = v2.x - px, cy = v2.y - py, cz = v2.z - pz;
            double la = std::sqrt(ax*ax + ay*ay + az*az);
            double lb = std::sqrt(bx*bx + by*by + bz*bz);
            double lc = std::sqrt(cx*cx + cy*cy + cz*cz);
            if (la < 1e-12 || lb < 1e-12 || lc < 1e-12) continue;
            double num = ax*(by*cz - bz*cy) + ay*(bz*cx - bx*cz) + az*(bx*cy - by*cx);
            double den = la*lb*lc + (ax*bx + ay*by + az*bz)*lc + (bx*cx + by*cy + bz*cz)*la + (cx*ax + cy*ay + cz*az)*lb;
            omega += 2.0 * std::atan2(num, den);
        }
        return omega / (4.0 * 3.14159265358979323846);
    }

    static inline void computeBaryUV(const ExactPt& a, const ExactPt& b, const ExactPt& c,
                                     const float* uvA, const float* uvB, const float* uvC,
                                     const ExactPt& p, float& outU, float& outV) {
        if (!uvA || !uvB || !uvC) { outU = 0.0f; outV = 0.0f; return; }
        double v0x = b.x - a.x, v0y = b.y - a.y, v0z = b.z - a.z;
        double v1x = c.x - a.x, v1y = c.y - a.y, v1z = c.z - a.z;
        double v2x = p.x - a.x, v2y = p.y - a.y, v2z = p.z - a.z;
        double d00 = v0x*v0x + v0y*v0y + v0z*v0z;
        double d01 = v0x*v1x + v0y*v1y + v0z*v1z;
        double d11 = v1x*v1x + v1y*v1y + v1z*v1z;
        double d20 = v2x*v0x + v2y*v0y + v2z*v0z;
        double d21 = v2x*v1x + v2y*v1y + v2z*v1z;
        double denom = d00 * d11 - d01 * d01;
        if (std::fabs(denom) < 1e-24) { outU = uvA[0]; outV = uvA[1]; return; }
        double w1 = (d11 * d20 - d01 * d21) / denom;
        double w2 = (d00 * d21 - d01 * d20) / denom;
        double w0 = 1.0 - w1 - w2;
        outU = (float)(w0 * uvA[0] + w1 * uvB[0] + w2 * uvC[0]);
        outV = (float)(w0 * uvA[1] + w1 * uvB[1] + w2 * uvC[1]);
    }

    template <typename CoordT>
    static void run(const CoordT* posA, const float* uvA, const uint32_t* idxA, const uint16_t* matA, int32_t vA, int32_t tA,
                    const CoordT* posB, const float* uvB, const uint32_t* idxB, const uint16_t* matB, int32_t vB, int32_t tB,
                    int op, ApexOutMesh& out) {
        out.clear();
        if (vA < 3 || tA < 1 || vB < 3 || tB < 1) return;

        float boxA[6] = {1e30f, 1e30f, 1e30f, -1e30f, -1e30f, -1e30f};
        float boxB[6] = {1e30f, 1e30f, 1e30f, -1e30f, -1e30f, -1e30f};
        for (int32_t i = 0; i < vA; ++i) {
            float x = (float)posA[3*i], y = (float)posA[3*i+1], z = (float)posA[3*i+2];
            if (x < boxA[0]) boxA[0] = x;
            if (x > boxA[3]) boxA[3] = x;
            if (y < boxA[1]) boxA[1] = y;
            if (y > boxA[4]) boxA[4] = y;
            if (z < boxA[2]) boxA[2] = z;
            if (z > boxA[5]) boxA[5] = z;
        }
        for (int32_t i = 0; i < vB; ++i) {
            float x = (float)posB[3*i], y = (float)posB[3*i+1], z = (float)posB[3*i+2];
            if (x < boxB[0]) boxB[0] = x;
            if (x > boxB[3]) boxB[3] = x;
            if (y < boxB[1]) boxB[1] = y;
            if (y > boxB[4]) boxB[4] = y;
            if (z < boxB[2]) boxB[2] = z;
            if (z > boxB[5]) boxB[5] = z;
        }
        double span = 1.0;
        for (int k = 0; k < 3; ++k) {
            double lo = std::min((double)boxA[k], (double)boxB[k]);
            double hi = std::max((double)boxA[k+3], (double)boxB[k+3]);
            if (hi - lo > span) span = hi - lo;
        }
        float ovPad = (float)std::max(span * 1e-4, 1e-5);
        float ovBox[6] = {
            std::max(boxA[0], boxB[0]) - ovPad, std::max(boxA[1], boxB[1]) - ovPad, std::max(boxA[2], boxB[2]) - ovPad,
            std::min(boxA[3], boxB[3]) + ovPad, std::min(boxA[4], boxB[4]) + ovPad, std::min(boxA[5], boxB[5]) + ovPad
        };
        if (ovBox[0] > ovBox[3] || ovBox[1] > ovBox[4] || ovBox[2] > ovBox[5]) {
            if (op == 2) return;
            out.pos.reserve((size_t)(op == 1 ? vA + vB : vA) * 3);
            out.uv.reserve((size_t)(op == 1 ? vA + vB : vA) * 2);
            out.idx.reserve((size_t)(op == 1 ? tA + tB : tA) * 3);
            out.mat.reserve((size_t)(op == 1 ? tA + tB : tA));
            for (int32_t i = 0; i < vA; ++i) {
                out.pos.push_back((float)posA[3*i]); out.pos.push_back((float)posA[3*i+1]); out.pos.push_back((float)posA[3*i+2]);
                out.uv.push_back(uvA ? uvA[2*i] : 0.0f); out.uv.push_back(uvA ? uvA[2*i+1] : 0.0f);
            }
            for (int32_t t = 0; t < tA; ++t) {
                out.idx.push_back(idxA[3*t]); out.idx.push_back(idxA[3*t+1]); out.idx.push_back(idxA[3*t+2]);
                out.mat.push_back(matA ? matA[t] : 0);
            }
            if (op == 1) {
                uint32_t off = (uint32_t)vA;
                for (int32_t i = 0; i < vB; ++i) {
                    out.pos.push_back((float)posB[3*i]); out.pos.push_back((float)posB[3*i+1]); out.pos.push_back((float)posB[3*i+2]);
                    out.uv.push_back(uvB ? uvB[2*i] : 0.0f); out.uv.push_back(uvB ? uvB[2*i+1] : 0.0f);
                }
                for (int32_t t = 0; t < tB; ++t) {
                    out.idx.push_back(idxB[3*t] + off); out.idx.push_back(idxB[3*t+1] + off); out.idx.push_back(idxB[3*t+2] + off);
                    out.mat.push_back(matB ? matB[t] : 1);
                }
            }
            return;
        }

        ExactPool pool;
        pool.pts.reserve((size_t)vA + (size_t)vB + 4096);
        FlatHash64 evm;
        evm.init((size_t)vA + (size_t)vB + 256);

        FlatMesh mA, mB;
        mA.buildFromIndexed(posA, idxA, vA, tA, pool, evm, 1e-6, ovBox);
        mB.buildFromIndexed(posB, idxB, vB, tB, pool, evm, 1e-6, ovBox);
        size_t nTA = mA.triCount(), nTB = mB.triCount();
        if (!nTA || !nTB) return;

        std::vector<std::pair<uint32_t, uint32_t>> pairs;
        QBVH4::collectOverlaps(mA.bvh, mA.boxes, mB.bvh, mB.boxes, pairs);

        CoRefiner cr(pool, span);
        cr.run(mA, mB, pairs);

        auto propagateEdgeSplits = [&](const FlatMesh& m, const std::vector<std::vector<CoRefiner::Seg>>& segs,
                                       std::vector<std::vector<uint32_t>>& extraV, std::vector<uint8_t>& refined) {
            size_t nT = m.triCount();
            extraV.assign(nT, {});
            refined.assign(nT, 0);
            FlatHash64 eHead;
            eHead.init(1024);
            std::vector<uint32_t> eVal;
            std::vector<int32_t> eNext;
            std::vector<uint32_t> seedTris;
            seedTris.reserve(1024);
            for (size_t t = 0; t < nT; ++t) {
                if (segs[t].empty()) continue;
                refined[t] = 1;
                seedTris.push_back((uint32_t)t);
                uint32_t tv[3] = {m.tris[3*t], m.tris[3*t+1], m.tris[3*t+2]};
                int uA, vA_;
                CoRefiner::dominantAxes(pool, tv[0], tv[1], tv[2], uA, vA_);
                for (const auto& s : segs[t]) {
                    uint32_t eps[2] = {s.u, s.v};
                    for (uint32_t p : eps) {
                        for (int e = 0; e < 3; ++e) {
                            uint32_t a = tv[e], b = tv[(e+1)%3];
                            const ExactPt& pp = pool[p];
                            bool onEdge = false;
                            if (pp.kind == ExactPt::LPI && ((pp.refs[0] == a && pp.refs[1] == b) || (pp.refs[0] == b && pp.refs[1] == a))) {
                                onEdge = true;
                            } else if (p != a && p != b) {
                                const ExactPt& pa = pool[a]; const ExactPt& pb = pool[b];
                                double ax = pa.coord(uA), ay = pa.coord(vA_);
                                double bx = pb.coord(uA), by = pb.coord(vA_);
                                double px_ = pp.coord(uA), py_ = pp.coord(vA_);
                                double pad = (pp.err + 1e-9) * (std::fabs(bx - ax) + std::fabs(by - ay) + 1.0) * 16.0;
                                if (px_ >= std::min(ax, bx) - pad && px_ <= std::max(ax, bx) + pad &&
                                    py_ >= std::min(ay, by) - pad && py_ <= std::max(ay, by) + pad) {
                                    double det = (ax - px_) * (by - py_) - (ay - py_) * (bx - px_);
                                    if (std::fabs(det) <= pad * (std::fabs(bx - ax) + std::fabs(by - ay) + 1.0)) {
                                        onEdge = LocalTri2D::ptOnSegStrict2D(pool, p, a, b, uA, vA_);
                                    }
                                }
                            }
                            if (onEdge) {
                                uint64_t ek = LocalTri2D::edgeKey(a, b);
                                int32_t& hd = eHead.upsert(ek, -1);
                                bool dup = false;
                                for (int32_t c = hd; c >= 0; c = eNext[(size_t)c]) {
                                    if (eVal[(size_t)c] == p) { dup = true; break; }
                                }
                                if (!dup) {
                                    int32_t nid = (int32_t)eVal.size();
                                    eVal.push_back(p);
                                    eNext.push_back(hd);
                                    hd = nid;
                                }
                            }
                        }
                    }
                }
            }
            if (eVal.empty()) return;
            std::vector<uint8_t> cand(nT, 0);
            std::vector<uint32_t> candList;
            candList.reserve(seedTris.size() * 4);
            for (uint32_t st : seedTris) {
                if (!cand[st]) { cand[st] = 1; candList.push_back(st); }
                for (int e = 0; e < 3; ++e) {
                    int32_t nb = m.adj[3*(size_t)st + (size_t)e];
                    if (nb >= 0 && !cand[(size_t)nb]) { cand[(size_t)nb] = 1; candList.push_back((uint32_t)nb); }
                }
            }
            if (!m.isClosed || m.hasNonManifold) {
                for (size_t t = 0; t < nT; ++t) {
                    if (!cand[t]) {
                        const float* b = &m.boxes[t * 6];
                        if (b[0] <= ovBox[3] && b[3] >= ovBox[0] && b[1] <= ovBox[4] && b[4] >= ovBox[1] && b[2] <= ovBox[5] && b[5] >= ovBox[2]) {
                            cand[t] = 1; candList.push_back((uint32_t)t);
                        }
                    }
                }
            }
            for (uint32_t t : candList) {
                uint32_t tv[3] = {m.tris[3*(size_t)t], m.tris[3*(size_t)t+1], m.tris[3*(size_t)t+2]};
                for (int e = 0; e < 3; ++e) {
                    int32_t* hd = eHead.find(LocalTri2D::edgeKey(tv[e], tv[(e+1)%3]));
                    if (!hd || *hd < 0) continue;
                    refined[t] = 1;
                    for (int32_t c = *hd; c >= 0; c = eNext[(size_t)c]) extraV[t].push_back(eVal[(size_t)c]);
                }
            }
        };

        std::vector<std::vector<uint32_t>> extraA, extraB;
        std::vector<uint8_t> refA, refB;
        propagateEdgeSplits(mA, cr.segsA, extraA, refA);
        propagateEdgeSplits(mB, cr.segsB, extraB, refB);

        std::unordered_map<uint32_t, std::vector<uint32_t>> copAtoB, copBtoA;
        for (const auto& cp : cr.coplanarPairs) {
            copAtoB[cp.first].push_back(cp.second);
            copBtoA[cp.second].push_back(cp.first);
        }

        struct OutSubTri { uint32_t v[3]; uint32_t srcTri; uint16_t matId; bool fromA; bool flip; };
        std::vector<OutSubTri> keptSubs;
        keptSubs.reserve(4096);
        std::vector<uint8_t> keepTriA(nTA, 0), keepTriB(nTB, 0);

        auto triNormalDot = [&](const uint32_t A[3], const uint32_t B[3]) -> double {
            const ExactPt& a0 = pool[A[0]]; const ExactPt& a1 = pool[A[1]]; const ExactPt& a2 = pool[A[2]];
            const ExactPt& b0 = pool[B[0]]; const ExactPt& b1 = pool[B[1]]; const ExactPt& b2 = pool[B[2]];
            double nax = (a1.y-a0.y)*(a2.z-a0.z) - (a1.z-a0.z)*(a2.y-a0.y);
            double nay = (a1.z-a0.z)*(a2.x-a0.x) - (a1.x-a0.x)*(a2.z-a0.z);
            double naz = (a1.x-a0.x)*(a2.y-a0.y) - (a1.y-a0.y)*(a2.x-a0.x);
            double nbx = (b1.y-b0.y)*(b2.z-b0.z) - (b1.z-b0.z)*(b2.y-b0.y);
            double nby = (b1.z-b0.z)*(b2.x-b0.x) - (b1.x-b0.x)*(b2.z-b0.z);
            double nbz = (b1.x-b0.x)*(b2.y-b0.y) - (b1.y-b0.y)*(b2.x-b0.x);
            return nax*nbx + nay*nby + naz*nbz;
        };

        auto classifySide = [&](const FlatMesh& myM, const FlatMesh& otherM,
                                const std::vector<std::vector<CoRefiner::Seg>>& mySegs,
                                const std::vector<std::vector<uint32_t>>& myExtra,
                                const std::vector<uint8_t>& myRef,
                                const std::unordered_map<uint32_t, std::vector<uint32_t>>& copMap,
                                const uint16_t* myMat, std::vector<uint8_t>& keepTri,
                                bool isSideA, bool wantInside, bool flipOut) {
            size_t nT = myM.triCount();
            struct SubRec { uint32_t v[3]; uint32_t srcTri; uint16_t matId; int8_t copState; };
            std::vector<SubRec> allSubs;
            allSubs.reserve(4096);
            FlatHash64 seamEdges;
            seamEdges.init(4096);

            std::vector<uint32_t> subTris;
            for (size_t t = 0; t < nT; ++t) {
                if (!myRef[t]) continue;
                uint32_t baseV[3] = {myM.tris[3*t], myM.tris[3*t+1], myM.tris[3*t+2]};
                int uA = 0, vA_ = 1;
                CoRefiner::dominantAxes(pool, baseV[0], baseV[1], baseV[2], uA, vA_);
                std::vector<uint64_t> triSeams;
                LocalTri2D::triangulate(pool, cr, baseV, mySegs[t], myExtra[t], otherM.tris, subTris, &triSeams);
                for (uint64_t sk : triSeams) seamEdges.upsert(sk, 1) = 1;
                auto copIt = copMap.find((uint32_t)t);
                uint16_t mId = myMat ? myMat[t] : (isSideA ? 0 : 1);

                for (size_t s = 0; s < subTris.size(); s += 3) {
                    uint32_t sv[3] = {subTris[s], subTris[s+1], subTris[s+2]};
                    int8_t cState = 0;
                    if (copIt != copMap.end()) {
                        const ExactPt& p0 = pool[sv[0]]; const ExactPt& p1 = pool[sv[1]]; const ExactPt& p2 = pool[sv[2]];
                        double cx = (p0.x+p1.x+p2.x)/3.0, cy = (p0.y+p1.y+p2.y)/3.0, cz = (p0.z+p1.z+p2.z)/3.0;
                        uint32_t tmpC = pool.push(ExactPt::fromExplicit(cx, cy, cz));
                        for (uint32_t ot : copIt->second) {
                            uint32_t ov[3] = {otherM.tris[3*ot], otherM.tris[3*ot+1], otherM.tris[3*ot+2]};
                            if (cr.ptInTri2D(tmpC, ov[0], ov[1], ov[2], uA, vA_)) {
                                bool sameDir = triNormalDot(baseV, ov) > 0.0;
                                bool keep = (op == 0) ? (isSideA ? (!sameDir) : false) : (isSideA ? sameDir : false);
                                cState = keep ? 1 : -1;
                                break;
                            }
                        }
                        pool.pop();
                    }

                    allSubs.push_back({{sv[0], sv[1], sv[2]}, (uint32_t)t, mId, cState});
                    for (int e = 0; e < 3; ++e) {
                        uint32_t a = sv[e], b = sv[(e+1)%3];
                        uint64_t ek = LocalTri2D::edgeKey(a, b);
                        if (seamEdges.find(ek) != nullptr) continue;
                        for (const auto& sg : mySegs[t]) {
                            if ((a == sg.u && b == sg.v) || (a == sg.v && b == sg.u)) {
                                seamEdges.upsert(ek, 1) = 1;
                                break;
                            }
                            const ExactPt& pu = pool[sg.u]; const ExactPt& pv = pool[sg.v];
                            const ExactPt& pa = pool[a]; const ExactPt& pb = pool[b];
                            double ux = pu.coord(uA), uy = pu.coord(vA_);
                            double vx = pv.coord(uA), vy = pv.coord(vA_);
                            double scale = std::fabs(vx - ux) + std::fabs(vy - uy) + 1.0;
                            double pad = (pu.err + pv.err + pa.err + pb.err + 1e-9) * scale * scale * 16.0;
                            double da = (ux - pa.coord(uA)) * (vy - pa.coord(vA_)) - (uy - pa.coord(vA_)) * (vx - pa.coord(uA));
                            if (std::fabs(da) > pad) continue;
                            double db = (ux - pb.coord(uA)) * (vy - pb.coord(vA_)) - (uy - pb.coord(vA_)) * (vx - pb.coord(uA));
                            if (std::fabs(db) > pad) continue;
                            if (orient2dIndirect(pool, sg.u, sg.v, a, uA, vA_) == 0 &&
                                orient2dIndirect(pool, sg.u, sg.v, b, uA, vA_) == 0) {
                                seamEdges.upsert(ek, 1) = 1;
                                break;
                            }
                        }
                    }
                }
            }

            size_t nS = allSubs.size();
            std::vector<int32_t> subAdj(nS * 3, -1);
            FlatHash64 subEdgeMap;
            subEdgeMap.init(nS * 3 + 64);
            for (size_t i = 0; i < nS; ++i) {
                if (allSubs[i].copState != 0) continue;
                for (int e = 0; e < 3; ++e) {
                    uint64_t ek = LocalTri2D::edgeKey(allSubs[i].v[e], allSubs[i].v[(e+1)%3]);
                    if (seamEdges.find(ek) != nullptr) continue;
                    int32_t& slot = subEdgeMap.upsert(ek, -1);
                    if (slot == -1) {
                        slot = (int32_t)(i * 3 + (size_t)e);
                    } else if (slot >= 0) {
                        int32_t pt = slot / 3, pe = slot % 3;
                        subAdj[i * 3 + (size_t)e] = pt;
                        subAdj[(size_t)pt * 3 + (size_t)pe] = (int32_t)i;
                        slot = -2;
                    }
                }
            }

            std::vector<int32_t> touchSub(nT * 3, -1);
            if (myM.hasNonManifold) {
                for (size_t t = 0; t < nT; ++t) {
                    if (myRef[t]) continue;
                    const float* b = &myM.boxes[t * 6];
                    if (b[0] > ovBox[3] || b[3] < ovBox[0] || b[1] > ovBox[4] || b[4] < ovBox[1] || b[2] > ovBox[5] || b[5] < ovBox[2]) continue;
                    uint32_t tv[3] = {myM.tris[3*t], myM.tris[3*t+1], myM.tris[3*t+2]};
                    for (int e = 0; e < 3; ++e) {
                        uint64_t ek = LocalTri2D::edgeKey(tv[e], tv[(e+1)%3]);
                        if (seamEdges.find(ek) != nullptr) continue;
                        int32_t* f = subEdgeMap.find(ek);
                        if (f && *f >= 0) {
                            int32_t st = *f / 3, se = *f % 3;
                            touchSub[3*t + (size_t)e] = st;
                            subAdj[(size_t)st * 3 + (size_t)se] = (int32_t)(nS + t);
                        }
                    }
                }
            } else for (size_t rt = 0; rt < nT; ++rt) {
                if (!myRef[rt]) continue;
                for (int re = 0; re < 3; ++re) {
                    int32_t t = myM.adj[3*rt + (size_t)re];
                    if (t < 0 || myRef[(size_t)t]) continue;
                    uint32_t tv[3] = {myM.tris[3*(size_t)t], myM.tris[3*(size_t)t+1], myM.tris[3*(size_t)t+2]};
                    for (int e = 0; e < 3; ++e) {
                        if (myM.adj[3*(size_t)t + (size_t)e] != (int32_t)rt) continue;
                        uint64_t ek = LocalTri2D::edgeKey(tv[e], tv[(e+1)%3]);
                        if (seamEdges.find(ek) != nullptr) continue;
                        int32_t* f = subEdgeMap.find(ek);
                        if (f && *f >= 0) {
                            int32_t st = *f / 3, se = *f % 3;
                            touchSub[3*(size_t)t + (size_t)e] = st;
                            subAdj[(size_t)st * 3 + (size_t)se] = (int32_t)(nS + (size_t)t);
                        }
                    }
                }
            }

            for (size_t i = 0; i < nS; ++i) {
                if (allSubs[i].copState == 1) {
                    keptSubs.push_back({{allSubs[i].v[0], allSubs[i].v[1], allSubs[i].v[2]}, allSubs[i].srcTri, allSubs[i].matId, isSideA, flipOut});
                }
            }

            size_t totNodes = nS + nT;
            std::vector<uint8_t> vis(totNodes, 0);
            std::vector<uint32_t> q;
            q.reserve(totNodes);
            auto nodeArea2 = [&](uint32_t nid) -> double {
                uint32_t a, b, c;
                if (nid < nS) { a = allSubs[nid].v[0]; b = allSubs[nid].v[1]; c = allSubs[nid].v[2]; }
                else { size_t t = nid - nS; a = myM.tris[3*t]; b = myM.tris[3*t+1]; c = myM.tris[3*t+2]; }
                const ExactPt& pa = pool[a]; const ExactPt& pb = pool[b]; const ExactPt& pc = pool[c];
                double ux = pb.x-pa.x, uy = pb.y-pa.y, uz = pb.z-pa.z;
                double vx = pc.x-pa.x, vy = pc.y-pa.y, vz = pc.z-pa.z;
                double nx = uy*vz - uz*vy, ny = uz*vx - ux*vz, nz = ux*vy - uy*vx;
                return nx*nx + ny*ny + nz*nz;
            };
            for (size_t start = 0; start < totNodes; ++start) {
                if (vis[start]) continue;
                if (start < nS && allSubs[start].copState != 0) { vis[start] = 1; continue; }
                if (start >= nS && myRef[start - nS]) { vis[start] = 1; continue; }
                q.clear();
                q.push_back((uint32_t)start);
                vis[start] = 1;
                uint32_t bestN = (uint32_t)start;
                double bestA2 = -1.0;
                for (size_t qi = 0; qi < q.size(); ++qi) {
                    uint32_t cur = q[qi];
                    if (qi < 32 || (qi & 63u) == 0u) {
                        double a2 = nodeArea2(cur);
                        if (a2 > bestA2) { bestA2 = a2; bestN = cur; }
                    }
                    if (cur < nS) {
                        for (int e = 0; e < 3; ++e) {
                            int32_t nb = subAdj[(size_t)cur * 3 + (size_t)e];
                            if (nb >= 0 && !vis[(size_t)nb]) { vis[(size_t)nb] = 1; q.push_back((uint32_t)nb); }
                        }
                    } else {
                        size_t t = cur - nS;
                        for (int e = 0; e < 3; ++e) {
                            int32_t nb = myM.adj[3*t + (size_t)e];
                            if (nb >= 0 && !myRef[nb]) {
                                size_t nid = nS + (size_t)nb;
                                if (!vis[nid]) { vis[nid] = 1; q.push_back((uint32_t)nid); }
                            } else {
                                int32_t sb = touchSub[3*t + (size_t)e];
                                if (sb >= 0 && !vis[(size_t)sb]) { vis[(size_t)sb] = 1; q.push_back((uint32_t)sb); }
                            }
                        }
                    }
                }
                uint32_t ba, bb, bc;
                if (bestN < nS) { ba = allSubs[bestN].v[0]; bb = allSubs[bestN].v[1]; bc = allSubs[bestN].v[2]; }
                else { size_t t = bestN - nS; ba = myM.tris[3*t]; bb = myM.tris[3*t+1]; bc = myM.tris[3*t+2]; }
                const ExactPt& v0 = pool[ba]; const ExactPt& v1 = pool[bb]; const ExactPt& v2 = pool[bc];
                double px = (v0.x + v1.x + v2.x) / 3.0;
                double py = (v0.y + v1.y + v2.y) / 3.0;
                double pz = (v0.z + v1.z + v2.z) / 3.0;
                bool inside = otherM.isClosed ? isPointInsideFast(otherM, pool, px, py, pz)
                                              : (windingNumberExact(otherM, pool, px, py, pz) > 0.5);
                if (inside == wantInside) {
                    for (uint32_t nid : q) {
                        if (nid < nS) {
                            keptSubs.push_back({{allSubs[nid].v[0], allSubs[nid].v[1], allSubs[nid].v[2]}, allSubs[nid].srcTri, allSubs[nid].matId, isSideA, flipOut});
                        } else {
                            keepTri[nid - nS] = 1;
                        }
                    }
                }
            }
        };

        bool flipB = (op == 0);
        if (op == 0) {
            classifySide(mA, mB, cr.segsA, extraA, refA, copAtoB, matA, keepTriA, true,  false, false);
            classifySide(mB, mA, cr.segsB, extraB, refB, copBtoA, matB, keepTriB, false, true,  true);
        } else if (op == 1) {
            classifySide(mA, mB, cr.segsA, extraA, refA, copAtoB, matA, keepTriA, true,  false, false);
            classifySide(mB, mA, cr.segsB, extraB, refB, copBtoA, matB, keepTriB, false, false, false);
        } else {
            classifySide(mA, mB, cr.segsA, extraA, refA, copAtoB, matA, keepTriA, true,  true,  false);
            classifySide(mB, mA, cr.segsB, extraB, refB, copBtoA, matB, keepTriB, false, true,  false);
        }

        std::vector<int32_t> remap(pool.size(), -1);
        FlatHash64 f32Map;
        f32Map.init(keptSubs.size() + 64);
        size_t estT = keptSubs.size();
        for (uint8_t k : keepTriA) estT += k;
        for (uint8_t k : keepTriB) estT += k;
        out.pos.reserve(pool.size() * 3);
        out.uv.reserve(pool.size() * 2);
        out.idx.reserve(estT * 3);
        out.mat.reserve(estT);

        auto getOutV = [&](uint32_t vid, float u, float v) -> uint32_t {
            if (remap[vid] >= 0) return (uint32_t)remap[vid];
            const ExactPt& pt = pool[vid];
            float fx = (float)pt.x, fy = (float)pt.y, fz = (float)pt.z;
            if (pt.kind != ExactPt::EXPLICIT) {
                if (fx == 0.0f) fx = 0.0f;
                if (fy == 0.0f) fy = 0.0f;
                if (fz == 0.0f) fz = 0.0f;
                uint32_t ux, uy, uz;
                std::memcpy(&ux, &fx, 4); std::memcpy(&uy, &fy, 4); std::memcpy(&uz, &fz, 4);
                uint64_t fk = apexMix64(ux) ^ apexMix64((uint64_t)uy + 0x9e3779b97f4a7c15ULL) ^ apexMix64((uint64_t)uz + 0xbf58476d1ce4e5b9ULL);
                int32_t* fit = f32Map.find(fk);
                if (fit) { remap[vid] = *fit; return (uint32_t)*fit; }
                uint32_t nid = (uint32_t)(out.pos.size() / 3);
                out.pos.push_back(fx); out.pos.push_back(fy); out.pos.push_back(fz);
                out.uv.push_back(u); out.uv.push_back(v);
                f32Map.upsert(fk, (int32_t)nid) = (int32_t)nid;
                remap[vid] = (int32_t)nid;
                return nid;
            }
            uint32_t nid = (uint32_t)(out.pos.size() / 3);
            out.pos.push_back(fx); out.pos.push_back(fy); out.pos.push_back(fz);
            out.uv.push_back(u); out.uv.push_back(v);
            remap[vid] = (int32_t)nid;
            return nid;
        };

        for (size_t t = 0; t < nTA; ++t) {
            if (!keepTriA[t]) continue;
            uint32_t i0 = idxA[3*t], i1 = idxA[3*t+1], i2 = idxA[3*t+2];
            uint32_t v0 = getOutV(mA.tris[3*t],   uvA ? uvA[2*i0] : 0.0f, uvA ? uvA[2*i0+1] : 0.0f);
            uint32_t v1 = getOutV(mA.tris[3*t+1], uvA ? uvA[2*i1] : 0.0f, uvA ? uvA[2*i1+1] : 0.0f);
            uint32_t v2 = getOutV(mA.tris[3*t+2], uvA ? uvA[2*i2] : 0.0f, uvA ? uvA[2*i2+1] : 0.0f);
            if (v0 != v1 && v1 != v2 && v2 != v0) {
                out.idx.push_back(v0); out.idx.push_back(v1); out.idx.push_back(v2);
                out.mat.push_back(matA ? matA[t] : 0);
            }
        }
        for (size_t t = 0; t < nTB; ++t) {
            if (!keepTriB[t]) continue;
            uint32_t i0 = idxB[3*t], i1 = idxB[3*t + (flipB ? 2 : 1)], i2 = idxB[3*t + (flipB ? 1 : 2)];
            uint32_t v0 = getOutV(mB.tris[3*t],                     uvB ? uvB[2*i0] : 0.0f, uvB ? uvB[2*i0+1] : 0.0f);
            uint32_t v1 = getOutV(mB.tris[3*t + (flipB ? 2 : 1)],   uvB ? uvB[2*i1] : 0.0f, uvB ? uvB[2*i1+1] : 0.0f);
            uint32_t v2 = getOutV(mB.tris[3*t + (flipB ? 1 : 2)],   uvB ? uvB[2*i2] : 0.0f, uvB ? uvB[2*i2+1] : 0.0f);
            if (v0 != v1 && v1 != v2 && v2 != v0) {
                out.idx.push_back(v0); out.idx.push_back(v1); out.idx.push_back(v2);
                out.mat.push_back(matB ? matB[t] : 1);
            }
        }
        for (const auto& s : keptSubs) {
            uint32_t a = s.v[0], b = s.flip ? s.v[2] : s.v[1], c = s.flip ? s.v[1] : s.v[2];
            const FlatMesh& sm = s.fromA ? mA : mB;
            const uint32_t* sIdx = s.fromA ? idxA : idxB;
            const float* sUV = s.fromA ? uvA : uvB;
            uint32_t st = s.srcTri;
            const ExactPt& ta = pool[sm.tris[3*st]];
            const ExactPt& tb = pool[sm.tris[3*st+1]];
            const ExactPt& tc = pool[sm.tris[3*st+2]];
            const float* u0 = sUV ? &sUV[2 * sIdx[3*st]]   : nullptr;
            const float* u1 = sUV ? &sUV[2 * sIdx[3*st+1]] : nullptr;
            const float* u2 = sUV ? &sUV[2 * sIdx[3*st+2]] : nullptr;
            float ua, va, ub, vb, uc, vc;
            computeBaryUV(ta, tb, tc, u0, u1, u2, pool[a], ua, va);
            computeBaryUV(ta, tb, tc, u0, u1, u2, pool[b], ub, vb);
            computeBaryUV(ta, tb, tc, u0, u1, u2, pool[c], uc, vc);
            uint32_t v0 = getOutV(a, ua, va), v1 = getOutV(b, ub, vb), v2 = getOutV(c, uc, vc);
            if (v0 != v1 && v1 != v2 && v2 != v0) {
                out.idx.push_back(v0); out.idx.push_back(v1); out.idx.push_back(v2);
                out.mat.push_back(s.matId);
            }
        }

        for (int zpass = 0; zpass < 6; ++zpass) {
            size_t zT = out.idx.size() / 3;
            size_t zV = out.pos.size() / 3;
            if (zT < 4 || zV < 3) break;
            std::vector<uint32_t> zdeg(zV + 1, 0);
            for (size_t t = 0; t < zT; ++t) {
                uint32_t a = out.idx[3*t], b = out.idx[3*t+1], c = out.idx[3*t+2];
                zdeg[std::min(a, b) + 1]++; zdeg[std::min(b, c) + 1]++; zdeg[std::min(c, a) + 1]++;
            }
            for (size_t i = 1; i <= zV; ++i) zdeg[i] += zdeg[i - 1];
            std::vector<uint32_t> zeMax(zdeg[zV]);
            std::vector<uint32_t> zcur = zdeg;
            for (size_t t = 0; t < zT; ++t) {
                uint32_t a = out.idx[3*t], b = out.idx[3*t+1], c = out.idx[3*t+2];
                zeMax[zcur[std::min(a, b)]++] = std::max(a, b);
                zeMax[zcur[std::min(b, c)]++] = std::max(b, c);
                zeMax[zcur[std::min(c, a)]++] = std::max(c, a);
            }
            std::vector<uint32_t> openVerts;
            FlatHash64 zec;
            for (size_t u = 0; u < zV; ++u) {
                uint32_t st = zdeg[u], en = zdeg[u + 1];
                for (uint32_t pi = st; pi < en; ++pi) {
                    uint32_t mx = zeMax[pi];
                    if (mx == UINT32_MAX) continue;
                    int cnt = 1;
                    for (uint32_t qi = pi + 1; qi < en; ++qi) {
                        if (zeMax[qi] == mx) { cnt++; zeMax[qi] = UINT32_MAX; }
                    }
                    if (cnt == 1) {
                        openVerts.push_back((uint32_t)u); openVerts.push_back(mx);
                        if (!zec.mask) zec.init(256);
                        zec.upsert(((uint64_t)u << 32) | mx, 1) = 1;
                    }
                }
            }
            if (openVerts.empty()) break;
            std::sort(openVerts.begin(), openVerts.end());
            openVerts.erase(std::unique(openVerts.begin(), openVerts.end()), openVerts.end());
            if (openVerts.size() > 512) break;
            double tol = span * (zpass < 2 ? 1e-5 : (zpass < 4 ? 5e-5 : 2e-4));
            double tol2 = tol * tol;
            bool anyChange = false;
            std::vector<uint32_t> vRemap(zV);
            std::iota(vRemap.begin(), vRemap.end(), 0u);
            for (size_t i = 0; i < openVerts.size(); ++i) {
                uint32_t vi = openVerts[i];
                if (vRemap[vi] != vi) continue;
                double ix = out.pos[3*vi], iy = out.pos[3*vi+1], iz = out.pos[3*vi+2];
                for (size_t j = i + 1; j < openVerts.size(); ++j) {
                    uint32_t vj = openVerts[j];
                    if (vRemap[vj] != vj) continue;
                    double dx = out.pos[3*vj]-ix, dy = out.pos[3*vj+1]-iy, dz = out.pos[3*vj+2]-iz;
                    if (dx*dx + dy*dy + dz*dz <= tol2) { vRemap[vj] = vi; anyChange = true; }
                }
            }
            if (anyChange) {
                size_t w = 0;
                for (size_t t = 0; t < zT; ++t) {
                    uint32_t a = vRemap[out.idx[3*t]], b = vRemap[out.idx[3*t+1]], c = vRemap[out.idx[3*t+2]];
                    if (a == b || b == c || c == a) continue;
                    out.idx[3*w] = a; out.idx[3*w+1] = b; out.idx[3*w+2] = c;
                    out.mat[w] = out.mat[t]; w++;
                }
                out.idx.resize(w * 3); out.mat.resize(w);
                continue;
            }
            bool splitAny = false;
            std::vector<uint32_t> nextIdx; nextIdx.reserve(out.idx.size() + 64);
            std::vector<uint16_t> nextMat; nextMat.reserve(out.mat.size() + 32);
            for (size_t t = 0; t < zT; ++t) {
                uint32_t vs[3] = {out.idx[3*t], out.idx[3*t+1], out.idx[3*t+2]};
                bool triSplit = false;
                for (int e = 0; e < 3 && !triSplit; ++e) {
                    uint32_t u = vs[e], v = vs[(e+1)%3], opp = vs[(e+2)%3];
                    int32_t* cnt = zec.find(((uint64_t)std::min(u, v) << 32) | std::max(u, v));
                    if (!cnt || *cnt != 1) continue;
                    double ux = out.pos[3*u], uy = out.pos[3*u+1], uz = out.pos[3*u+2];
                    double dx = out.pos[3*v]-ux, dy = out.pos[3*v+1]-uy, dz = out.pos[3*v+2]-uz;
                    double dl2 = dx*dx + dy*dy + dz*dz;
                    if (dl2 < 1e-24) continue;
                    for (uint32_t cv : openVerts) {
                        if (cv == u || cv == v || cv == opp) continue;
                        double cx_ = out.pos[3*cv]-ux, cy_ = out.pos[3*cv+1]-uy, cz_ = out.pos[3*cv+2]-uz;
                        double tt = (cx_*dx + cy_*dy + cz_*dz) / dl2;
                        if (tt <= 1e-6 || tt >= 1.0 - 1e-6) continue;
                        double rx = cx_ - tt*dx, ry = cy_ - tt*dy, rz = cz_ - tt*dz;
                        if (rx*rx + ry*ry + rz*rz <= tol2) {
                            nextIdx.push_back(u); nextIdx.push_back(cv); nextIdx.push_back(opp); nextMat.push_back(out.mat[t]);
                            nextIdx.push_back(cv); nextIdx.push_back(v); nextIdx.push_back(opp); nextMat.push_back(out.mat[t]);
                            triSplit = true; splitAny = true; break;
                        }
                    }
                }
                if (!triSplit) {
                    nextIdx.push_back(vs[0]); nextIdx.push_back(vs[1]); nextIdx.push_back(vs[2]);
                    nextMat.push_back(out.mat[t]);
                }
            }
            if (!splitAny) break;
            out.idx.swap(nextIdx); out.mat.swap(nextMat);
        }
        size_t nT = out.idx.size() / 3;
        size_t nVOut = out.pos.size() / 3;
        if (nT >= 2 && nVOut > 0) {
            std::vector<uint32_t> deg(nVOut + 1, 0);
            for (size_t t = 0; t < nT; ++t) deg[std::min({out.idx[3*t], out.idx[3*t+1], out.idx[3*t+2]}) + 1]++;
            for (size_t i = 1; i <= nVOut; ++i) deg[i] += deg[i - 1];
            std::vector<uint64_t> tKey(nT);
            std::vector<uint32_t> tId(nT);
            std::vector<uint32_t> cur = deg;
            for (size_t t = 0; t < nT; ++t) {
                uint32_t s[3] = {out.idx[3*t], out.idx[3*t+1], out.idx[3*t+2]};
                if (s[0] > s[1]) std::swap(s[0], s[1]);
                if (s[1] > s[2]) std::swap(s[1], s[2]);
                if (s[0] > s[1]) std::swap(s[0], s[1]);
                uint32_t p = cur[s[0]]++;
                tKey[p] = ((uint64_t)s[1] << 32) | s[2];
                tId[p] = (uint32_t)t;
            }
            std::vector<uint8_t> dead(nT, 0);
            bool anyDead = false;
            for (size_t u = 0; u < nVOut; ++u) {
                uint32_t s = deg[u], en = deg[u + 1];
                if (en - s < 2) continue;
                for (uint32_t p = s; p < en; ++p) {
                    if (dead[tId[p]]) continue;
                    uint64_t kp = tKey[p];
                    for (uint32_t q = p + 1; q < en; ++q) {
                        if (tKey[q] == kp && !dead[tId[q]]) {
                            dead[tId[p]] = 1; dead[tId[q]] = 1; anyDead = true; break;
                        }
                    }
                }
            }
            if (anyDead) {
                size_t w = 0;
                for (size_t t = 0; t < nT; ++t) {
                    if (dead[t]) continue;
                    out.idx[3*w] = out.idx[3*t]; out.idx[3*w+1] = out.idx[3*t+1]; out.idx[3*w+2] = out.idx[3*t+2];
                    out.mat[w] = out.mat[t];
                    w++;
                }
                out.idx.resize(w * 3);
                out.mat.resize(w);
            }
        }
    }
};

}

namespace qorcut_apex {

struct ApexPatchDiff {
    bool fullRebuild = false;
    std::vector<uint32_t> deadTriIds;
    uint32_t appendVertStart = 0;
    uint32_t appendVertCount = 0;
    uint32_t appendTriStart = 0;
    uint32_t appendTriCount = 0;
};

struct ApexLiveSession {
    static constexpr int32_t GN = 32;
    static constexpr int32_t GCELLS = GN * GN * GN;

    std::vector<double> posD;
    std::vector<float> uv;
    std::vector<uint32_t> idx;
    std::vector<uint16_t> mat;
    std::vector<uint8_t> alive;
    std::vector<float> triBoxes;

    std::vector<std::vector<uint32_t>> cells;
    std::vector<uint32_t> stamp;
    uint32_t curStamp = 0;
    double gMin[3] = {-1.0, -1.0, -1.0};
    double gMax[3] = { 1.0,  1.0,  1.0};
    double invCell[3] = {1.0, 1.0, 1.0};
    int32_t aliveCount = 0;
    FlatHash64 vertMap;

    void clear() {
        std::vector<double>().swap(posD);
        std::vector<float>().swap(uv);
        std::vector<uint32_t>().swap(idx);
        std::vector<uint16_t>().swap(mat);
        std::vector<uint8_t>().swap(alive);
        std::vector<float>().swap(triBoxes);
        std::vector<std::vector<uint32_t>>().swap(cells);
        std::vector<uint32_t>().swap(stamp);
        vertMap.clear();
        curStamp = 0;
        aliveCount = 0;
    }

    size_t memoryBytes() const {
        size_t tot = posD.capacity() * sizeof(double) + uv.capacity() * sizeof(float)
                   + idx.capacity() * sizeof(uint32_t) + mat.capacity() * sizeof(uint16_t)
                   + alive.capacity() + triBoxes.capacity() * sizeof(float)
                   + stamp.capacity() * sizeof(uint32_t)
                   + vertMap.keys.capacity() * sizeof(uint64_t) + vertMap.vals.capacity() * sizeof(int32_t);
        tot += cells.capacity() * sizeof(std::vector<uint32_t>);
        for (const auto& c : cells) tot += c.capacity() * sizeof(uint32_t);
        return tot;
    }

    inline int32_t clampG(int32_t v) const { return v < 0 ? 0 : (v >= GN ? GN - 1 : v); }

    inline uint32_t nextStamp() {
        if (++curStamp == 0) {
            std::fill(stamp.begin(), stamp.end(), 0);
            curStamp = 1;
        }
        size_t nT = alive.size();
        if (stamp.size() < nT) stamp.resize(nT, 0);
        return curStamp;
    }

    static inline uint64_t hashD3(double x, double y, double z) {
        if (x == 0.0) x = 0.0;
        if (y == 0.0) y = 0.0;
        if (z == 0.0) z = 0.0;
        uint64_t ux, uy, uz;
        std::memcpy(&ux, &x, 8); std::memcpy(&uy, &y, 8); std::memcpy(&uz, &z, 8);
        return apexMix64(ux) ^ apexMix64(uy + 0x9e3779b97f4a7c15ULL) ^ apexMix64(uz + 0xbf58476d1ce4e5b9ULL);
    }

    uint32_t internSessionVert(double x, double y, double z, float u, float v) {
        uint64_t k = hashD3(x, y, z);
        int32_t* f = vertMap.find(k);
        if (f) {
            uint32_t id = (uint32_t)*f;
            if (posD[3*id] == x && posD[3*id+1] == y && posD[3*id+2] == z) return id;
        }
        uint32_t nid = (uint32_t)(posD.size() / 3);
        posD.push_back(x); posD.push_back(y); posD.push_back(z);
        uv.push_back(u); uv.push_back(v);
        vertMap.upsert(k, (int32_t)nid) = (int32_t)nid;
        return nid;
    }

    void insertTriToGrid(uint32_t tid) {
        const float* pb = &triBoxes[(size_t)tid * 6];
        int32_t x0 = clampG((int32_t)(((double)pb[0] - gMin[0]) * invCell[0]));
        int32_t x1 = clampG((int32_t)(((double)pb[3] - gMin[0]) * invCell[0]));
        int32_t y0 = clampG((int32_t)(((double)pb[1] - gMin[1]) * invCell[1]));
        int32_t y1 = clampG((int32_t)(((double)pb[4] - gMin[1]) * invCell[1]));
        int32_t z0 = clampG((int32_t)(((double)pb[2] - gMin[2]) * invCell[2]));
        int32_t z1 = clampG((int32_t)(((double)pb[5] - gMin[2]) * invCell[2]));
        for (int32_t z = z0; z <= z1; ++z)
        for (int32_t y = y0; y <= y1; ++y)
        for (int32_t x = x0; x <= x1; ++x) {
            cells[(size_t)((z * GN + y) * GN + x)].push_back(tid);
        }
    }

    uint32_t appendTriRaw(uint32_t a, uint32_t b, uint32_t c, uint16_t mId) {
        uint32_t tid = (uint32_t)alive.size();
        idx.push_back(a); idx.push_back(b); idx.push_back(c);
        mat.push_back(mId);
        alive.push_back(1);
        stamp.push_back(0);
        double ax = posD[3*a], ay = posD[3*a+1], az = posD[3*a+2];
        double bx = posD[3*b], by = posD[3*b+1], bz = posD[3*b+2];
        double cx = posD[3*c], cy = posD[3*c+1], cz = posD[3*c+2];
        float pad = 1e-5f;
        triBoxes.push_back((float)std::min({ax, bx, cx}) - pad);
        triBoxes.push_back((float)std::min({ay, by, cy}) - pad);
        triBoxes.push_back((float)std::min({az, bz, cz}) - pad);
        triBoxes.push_back((float)std::max({ax, bx, cx}) + pad);
        triBoxes.push_back((float)std::max({ay, by, cy}) + pad);
        triBoxes.push_back((float)std::max({az, bz, cz}) + pad);
        aliveCount++;
        insertTriToGrid(tid);
        return tid;
    }

    bool begin(const float* pos, const float* inUV, const uint32_t* inIdx, const uint16_t* inMat,
               int32_t vCnt, int32_t tCnt, double padFactor = 1.5) {
        clear();
        if (vCnt < 3 || tCnt < 1) return false;
        double x0 = 1e30, y0 = 1e30, z0 = 1e30, x1 = -1e30, y1 = -1e30, z1 = -1e30;
        for (int32_t i = 0; i < vCnt; ++i) {
            double x = pos[3*i], y = pos[3*i+1], z = pos[3*i+2];
            if (x < x0) x0 = x;
            if (x > x1) x1 = x;
            if (y < y0) y0 = y;
            if (y > y1) y1 = y;
            if (z < z0) z0 = z;
            if (z > z1) z1 = z;
        }
        double cx = 0.5 * (x0 + x1), cy = 0.5 * (y0 + y1), cz = 0.5 * (z0 + z1);
        double hs = std::max({x1 - x0, y1 - y0, z1 - z0, 1e-3}) * 0.5 * padFactor;
        gMin[0] = cx - hs; gMax[0] = cx + hs;
        gMin[1] = cy - hs; gMax[1] = cy + hs;
        gMin[2] = cz - hs; gMax[2] = cz + hs;
        for (int k = 0; k < 3; ++k) invCell[k] = (double)GN / (gMax[k] - gMin[k]);
        cells.assign((size_t)GCELLS, {});

        vertMap.init((size_t)vCnt + 128);
        posD.reserve((size_t)vCnt * 3 + 1024);
        uv.reserve((size_t)vCnt * 2 + 1024);
        std::vector<uint32_t> vIds((size_t)vCnt);
        for (int32_t i = 0; i < vCnt; ++i) {
            vIds[i] = internSessionVert((double)pos[3*i], (double)pos[3*i+1], (double)pos[3*i+2],
                                        inUV ? inUV[2*i] : 0.0f, inUV ? inUV[2*i+1] : 0.0f);
        }
        idx.reserve((size_t)tCnt * 3 + 2048);
        mat.reserve((size_t)tCnt + 1024);
        alive.reserve((size_t)tCnt + 1024);
        stamp.reserve((size_t)tCnt + 1024);
        triBoxes.reserve((size_t)tCnt * 6 + 4096);
        for (int32_t t = 0; t < tCnt; ++t) {
            uint32_t a = vIds[inIdx[3*t]], b = vIds[inIdx[3*t+1]], c = vIds[inIdx[3*t+2]];
            if (a == b || b == c || c == a) continue;
            appendTriRaw(a, b, c, inMat ? inMat[t] : 0);
        }
        return aliveCount > 0;
    }

    bool isPointInsideGrid(double px, double py, double pz) {
        if (aliveCount <= 0) return false;
        if (px < gMin[0] || px > gMax[0] || py < gMin[1] || py > gMax[1] || pz < gMin[2] || pz > gMax[2]) return false;
        auto castGridRay = [&](double dx, double dy, double dz, bool& ambig) -> int {
            ambig = false;
            int hits = 0;
            uint32_t st = nextStamp();
            int32_t gx = clampG((int32_t)((px - gMin[0]) * invCell[0]));
            int32_t gy = clampG((int32_t)((py - gMin[1]) * invCell[1]));
            int32_t gz = clampG((int32_t)((pz - gMin[2]) * invCell[2]));
            double cwX = (gMax[0] - gMin[0]) / GN, cwY = (gMax[1] - gMin[1]) / GN, cwZ = (gMax[2] - gMin[2]) / GN;
            int32_t stepX = dx >= 0 ? 1 : -1, stepY = dy >= 0 ? 1 : -1, stepZ = dz >= 0 ? 1 : -1;
            double nextX = gMin[0] + (gx + (stepX > 0 ? 1 : 0)) * cwX;
            double nextY = gMin[1] + (gy + (stepY > 0 ? 1 : 0)) * cwY;
            double nextZ = gMin[2] + (gz + (stepZ > 0 ? 1 : 0)) * cwZ;
            double tMaxX = (std::fabs(dx) > 1e-12) ? (nextX - px) / dx : 1e30;
            double tMaxY = (std::fabs(dy) > 1e-12) ? (nextY - py) / dy : 1e30;
            double tMaxZ = (std::fabs(dz) > 1e-12) ? (nextZ - pz) / dz : 1e30;
            double tDeltaX = (std::fabs(dx) > 1e-12) ? std::fabs(cwX / dx) : 1e30;
            double tDeltaY = (std::fabs(dy) > 1e-12) ? std::fabs(cwY / dy) : 1e30;
            double tDeltaZ = (std::fabs(dz) > 1e-12) ? std::fabs(cwZ / dz) : 1e30;

            while (gx >= 0 && gx < GN && gy >= 0 && gy < GN && gz >= 0 && gz < GN) {
                const auto& bucket = cells[(size_t)((gz * GN + gy) * GN + gx)];
                for (uint32_t tid : bucket) {
                    if (!alive[tid] || stamp[tid] == st) continue;
                    stamp[tid] = st;
                    uint32_t i0 = idx[3*tid], i1 = idx[3*tid+1], i2 = idx[3*tid+2];
                    double v0x = posD[3*i0], v0y = posD[3*i0+1], v0z = posD[3*i0+2];
                    double e1x = posD[3*i1]-v0x, e1y = posD[3*i1+1]-v0y, e1z = posD[3*i1+2]-v0z;
                    double e2x = posD[3*i2]-v0x, e2y = posD[3*i2+1]-v0y, e2z = posD[3*i2+2]-v0z;
                    double hx = dy*e2z - dz*e2y, hy = dz*e2x - dx*e2z, hz = dx*e2y - dy*e2x;
                    double a = e1x*hx + e1y*hy + e1z*hz;
                    if (std::fabs(a) < 1e-14) continue;
                    double f = 1.0 / a;
                    double sx = px - v0x, sy = py - v0y, sz = pz - v0z;
                    double u = f * (sx*hx + sy*hy + sz*hz);
                    if (u < 0.0 || u > 1.0) continue;
                    double qx = sy*e1z - sz*e1y, qy = sz*e1x - sx*e1z, qz = sx*e1y - sy*e1x;
                    double v = f * (dx*qx + dy*qy + dz*qz);
                    if (v < 0.0 || u + v > 1.0) continue;
                    double rt = f * (e2x*qx + e2y*qy + e2z*qz);
                    if (rt <= 1e-9) continue;
                    if (u < 1e-4 || v < 1e-4 || u + v > 1.0 - 1e-4) ambig = true;
                    hits++;
                }
                if (tMaxX < tMaxY) {
                    if (tMaxX < tMaxZ) { gx += stepX; tMaxX += tDeltaX; }
                    else               { gz += stepZ; tMaxZ += tDeltaZ; }
                } else {
                    if (tMaxY < tMaxZ) { gy += stepY; tMaxY += tDeltaY; }
                    else               { gz += stepZ; tMaxZ += tDeltaZ; }
                }
            }
            return hits & 1;
        };
        bool amb0 = false;
        int r0 = castGridRay(0.996194698, 0.071392411, 0.050182931, amb0);
        if (!amb0) return r0 != 0;
        bool amb1 = false, amb2 = false;
        int r1 = castGridRay(-0.713924113, 0.631928371, 0.301928371, amb1);
        int r2 = castGridRay(0.291837461, -0.819283741, 0.493827161, amb2);
        if (!amb1 && !amb2 && r1 == r2) return r1 != 0;
        bool amb3 = false, amb4 = false;
        int r3 = castGridRay(-0.412839172, -0.371829311, 0.831294711, amb3);
        int r4 = castGridRay(0.581927311, 0.719283711, -0.379182731, amb4);
        return (r0 + r1 + r2 + r3 + r4) >= 3;
    }

    int32_t applyPatch(const float* bPos, const float* bUV, const uint32_t* bIdx, const uint16_t* bMat,
                       int32_t vB, int32_t tB, int op, ApexPatchDiff& diff) {
        diff = ApexPatchDiff();
        if (vB < 3 || tB < 1) return aliveCount;

        float boxB[6] = {1e30f, 1e30f, 1e30f, -1e30f, -1e30f, -1e30f};
        for (int32_t i = 0; i < vB; ++i) {
            float x = bPos[3*i], y = bPos[3*i+1], z = bPos[3*i+2];
            if (x < boxB[0]) boxB[0] = x;
            if (x > boxB[3]) boxB[3] = x;
            if (y < boxB[1]) boxB[1] = y;
            if (y > boxB[4]) boxB[4] = y;
            if (z < boxB[2]) boxB[2] = z;
            if (z > boxB[5]) boxB[5] = z;
        }
        float pad = 1e-4f;
        boxB[0] -= pad; boxB[1] -= pad; boxB[2] -= pad;
        boxB[3] += pad; boxB[4] += pad; boxB[5] += pad;

        bool outOfGrid = (boxB[0] < gMin[0] || boxB[3] > gMax[0] || boxB[1] < gMin[1] || boxB[4] > gMax[1] || boxB[2] < gMin[2] || boxB[5] > gMax[2]);
        std::vector<uint32_t> nearIds;
        if (!outOfGrid && op != 2 && tB < 4096) {
            int32_t x0 = clampG((int32_t)(((double)boxB[0] - gMin[0]) * invCell[0]));
            int32_t x1 = clampG((int32_t)(((double)boxB[3] - gMin[0]) * invCell[0]));
            int32_t y0 = clampG((int32_t)(((double)boxB[1] - gMin[1]) * invCell[1]));
            int32_t y1 = clampG((int32_t)(((double)boxB[4] - gMin[1]) * invCell[1]));
            int32_t z0 = clampG((int32_t)(((double)boxB[2] - gMin[2]) * invCell[2]));
            int32_t z1 = clampG((int32_t)(((double)boxB[5] - gMin[2]) * invCell[2]));
            uint32_t st = nextStamp();
            for (int32_t z = z0; z <= z1; ++z)
            for (int32_t y = y0; y <= y1; ++y)
            for (int32_t x = x0; x <= x1; ++x) {
                auto& bucket = cells[(size_t)((z * GN + y) * GN + x)];
                size_t deadInCell = 0;
                for (uint32_t tid : bucket) {
                    if (!alive[tid]) { deadInCell++; continue; }
                    if (stamp[tid] == st) continue;
                    stamp[tid] = st;
                    if (QBVH4::boxOverlapF(&triBoxes[(size_t)tid * 6], boxB)) nearIds.push_back(tid);
                }
                if (deadInCell > 24 && deadInCell * 2 >= bucket.size()) {
                    size_t w = 0;
                    for (uint32_t tid : bucket) if (alive[tid]) bucket[w++] = tid;
                    bucket.resize(w);
                }
            }
        }

        if (!nearIds.empty() && !outOfGrid && op != 2 && tB < 4096 && nearIds.size() <= 2048) {
            std::unordered_map<uint32_t, uint8_t> nearVerts;
            nearVerts.reserve(nearIds.size() * 3);
            for (uint32_t tid : nearIds) {
                nearVerts[idx[3*tid]] = 1; nearVerts[idx[3*tid+1]] = 1; nearVerts[idx[3*tid+2]] = 1;
            }
            int32_t x0 = clampG((int32_t)(((double)boxB[0] - gMin[0]) * invCell[0]) - 1);
            int32_t x1 = clampG((int32_t)(((double)boxB[3] - gMin[0]) * invCell[0]) + 1);
            int32_t y0 = clampG((int32_t)(((double)boxB[1] - gMin[1]) * invCell[1]) - 1);
            int32_t y1 = clampG((int32_t)(((double)boxB[4] - gMin[1]) * invCell[1]) + 1);
            int32_t z0 = clampG((int32_t)(((double)boxB[2] - gMin[2]) * invCell[2]) - 1);
            int32_t z1 = clampG((int32_t)(((double)boxB[5] - gMin[2]) * invCell[2]) + 1);
            uint32_t st = curStamp;
            for (int32_t z = z0; z <= z1; ++z)
            for (int32_t y = y0; y <= y1; ++y)
            for (int32_t x = x0; x <= x1; ++x) {
                const auto& bucket = cells[(size_t)((z * GN + y) * GN + x)];
                for (uint32_t tid : bucket) {
                    if (!alive[tid] || stamp[tid] == st) continue;
                    if (nearVerts.count(idx[3*tid]) || nearVerts.count(idx[3*tid+1]) || nearVerts.count(idx[3*tid+2])) {
                        stamp[tid] = st;
                        nearIds.push_back(tid);
                    }
                }
            }
        }
        if (outOfGrid || op == 2 || tB >= 4096 || (nearIds.size() > 2048 && nearIds.size() * 4 > (size_t)aliveCount)) {
            ApexOutMesh curA, res;
            compactToFloatMesh(curA);
            ApexBoolean::run(curA.pos.data(), curA.uv.data(), curA.idx.data(), curA.mat.data(),
                             (int32_t)(curA.pos.size() / 3), (int32_t)(curA.idx.size() / 3),
                             bPos, bUV, bIdx, bMat, vB, tB, op, res);
            begin(res.pos.data(), res.uv.data(), res.idx.data(), res.mat.data(),
                  (int32_t)(res.pos.size() / 3), (int32_t)(res.idx.size() / 3), 1.5);
            diff.fullRebuild = true;
            return aliveCount;
        }

        if (nearIds.empty()) {
            bool bInA = isPointInsideGrid((double)bPos[0], (double)bPos[1], (double)bPos[2]);
            if ((op == 0 && bInA) || (op == 1 && !bInA)) {
                diff.appendVertStart = (uint32_t)(posD.size() / 3);
                diff.appendTriStart = (uint32_t)alive.size();
                std::vector<uint32_t> bIds((size_t)vB);
                for (int32_t i = 0; i < vB; ++i) {
                    bIds[i] = internSessionVert((double)bPos[3*i], (double)bPos[3*i+1], (double)bPos[3*i+2],
                                                bUV ? bUV[2*i] : 0.0f, bUV ? bUV[2*i+1] : 0.0f);
                }
                bool flipB = (op == 0);
                for (int32_t t = 0; t < tB; ++t) {
                    uint32_t a = bIds[bIdx[3*t]], b = bIds[bIdx[3*t + (flipB ? 2 : 1)]], c = bIds[bIdx[3*t + (flipB ? 1 : 2)]];
                    if (a != b && b != c && c != a) appendTriRaw(a, b, c, bMat ? bMat[t] : 1);
                }
                diff.appendVertCount = (uint32_t)(posD.size() / 3) - diff.appendVertStart;
                diff.appendTriCount = (uint32_t)alive.size() - diff.appendTriStart;
            }
            return aliveCount;
        }

        ExactPool pool;
        pool.pts.reserve(nearIds.size() * 2 + (size_t)vB + 512);
        FlatHash64 evm;
        evm.init(nearIds.size() * 2 + (size_t)vB + 128);

        FlatMesh locA, mB;
        std::vector<uint32_t> sessToPool;
        {
            std::unordered_map<uint32_t, uint32_t> s2p;
            s2p.reserve(nearIds.size() * 2);
            locA.tris.reserve(nearIds.size() * 3);
            locA.boxes.reserve(nearIds.size() * 6);
            for (uint32_t tid : nearIds) {
                uint32_t tv[3] = {idx[3*tid], idx[3*tid+1], idx[3*tid+2]};
                uint32_t pv[3];
                for (int k = 0; k < 3; ++k) {
                    auto it = s2p.find(tv[k]);
                    if (it != s2p.end()) {
                        pv[k] = it->second;
                    } else {
                        double x = posD[3*tv[k]], y = posD[3*tv[k]+1], z = posD[3*tv[k]+2];
                        uint32_t pid = pool.push(ExactPt::fromExplicit(x, y, z));
                        evm.upsert(hashD3(x, y, z), (int32_t)pid) = (int32_t)pid;
                        s2p[tv[k]] = pid;
                        pv[k] = pid;
                    }
                }
                locA.tris.push_back(pv[0]); locA.tris.push_back(pv[1]); locA.tris.push_back(pv[2]);
                const float* pb = &triBoxes[(size_t)tid * 6];
                for (int k = 0; k < 6; ++k) locA.boxes.push_back(pb[k]);
            }
            size_t nLA = locA.triCount();
            locA.adj.assign(nLA * 3, -1);
            locA.bvh.build(locA.boxes, nLA);
            locA.isClosed = true;
        }
        mB.buildFromIndexed(bPos, bIdx, vB, tB, pool, evm);

        std::vector<std::pair<uint32_t, uint32_t>> pairs;
        QBVH4::collectOverlaps(locA.bvh, locA.boxes, mB.bvh, mB.boxes, pairs);

        double span = std::max({(double)(boxB[3]-boxB[0]), (double)(boxB[4]-boxB[1]), (double)(boxB[5]-boxB[2]), 1e-3});
        CoRefiner cr(pool, span);
        cr.run(locA, mB, pairs);

        auto propLocal = [&](const FlatMesh& m, const std::vector<std::vector<CoRefiner::Seg>>& segs,
                             std::vector<std::vector<uint32_t>>& extraV, std::vector<uint8_t>& refined) {
            size_t nT = m.triCount();
            extraV.assign(nT, {});
            refined.assign(nT, 0);
            std::unordered_map<uint64_t, std::vector<uint32_t>> edgePts;
            for (size_t t = 0; t < nT; ++t) {
                if (segs[t].empty()) continue;
                refined[t] = 1;
                uint32_t tv[3] = {m.tris[3*t], m.tris[3*t+1], m.tris[3*t+2]};
                int uA, vA_;
                CoRefiner::dominantAxes(pool, tv[0], tv[1], tv[2], uA, vA_);
                for (const auto& s : segs[t]) {
                    uint32_t eps[2] = {s.u, s.v};
                    for (uint32_t p : eps) {
                        for (int e = 0; e < 3; ++e) {
                            uint32_t a = tv[e], b = tv[(e+1)%3];
                            if (LocalTri2D::ptOnSegStrict2D(pool, p, a, b, uA, vA_)) {
                                uint64_t ek = LocalTri2D::edgeKey(a, b);
                                auto& vec = edgePts[ek];
                                if (std::find(vec.begin(), vec.end(), p) == vec.end()) vec.push_back(p);
                            }
                        }
                    }
                }
            }
            if (edgePts.empty()) return;
            for (size_t t = 0; t < nT; ++t) {
                uint32_t tv[3] = {m.tris[3*t], m.tris[3*t+1], m.tris[3*t+2]};
                for (int e = 0; e < 3; ++e) {
                    auto it = edgePts.find(LocalTri2D::edgeKey(tv[e], tv[(e+1)%3]));
                    if (it == edgePts.end()) continue;
                    refined[t] = 1;
                    for (uint32_t p : it->second) extraV[t].push_back(p);
                }
            }
        };

        std::vector<std::vector<uint32_t>> extraA, extraB;
        std::vector<uint8_t> refA, refB;
        propLocal(locA, cr.segsA, extraA, refA);
        propLocal(mB, cr.segsB, extraB, refB);

        std::unordered_map<uint32_t, std::vector<uint32_t>> copAtoB, copBtoA;
        for (const auto& cp : cr.coplanarPairs) {
            copAtoB[cp.first].push_back(cp.second);
            copBtoA[cp.second].push_back(cp.first);
        }

        auto triNormalDot = [&](const uint32_t A[3], const uint32_t B[3]) -> double {
            const ExactPt& a0 = pool[A[0]]; const ExactPt& a1 = pool[A[1]]; const ExactPt& a2 = pool[A[2]];
            const ExactPt& b0 = pool[B[0]]; const ExactPt& b1 = pool[B[1]]; const ExactPt& b2 = pool[B[2]];
            double nax = (a1.y-a0.y)*(a2.z-a0.z) - (a1.z-a0.z)*(a2.y-a0.y);
            double nay = (a1.z-a0.z)*(a2.x-a0.x) - (a1.x-a0.x)*(a2.z-a0.z);
            double naz = (a1.x-a0.x)*(a2.y-a0.y) - (a1.y-a0.y)*(a2.x-a0.x);
            double nbx = (b1.y-b0.y)*(b2.z-b0.z) - (b1.z-b0.z)*(b2.y-b0.y);
            double nby = (b1.z-b0.z)*(b2.x-b0.x) - (b1.x-b0.x)*(b2.z-b0.z);
            double nbz = (b1.x-b0.x)*(b2.y-b0.y) - (b1.y-b0.y)*(b2.x-b0.x);
            return nax*nbx + nay*nby + naz*nbz;
        };

        struct NewTri { uint32_t v[3]; uint16_t mId; };
        std::vector<NewTri> toAppend;
        toAppend.reserve(nearIds.size() * 2 + (size_t)tB * 2);

        auto classifyLocalFlood = [&](const FlatMesh& myM, const FlatMesh& otherM,
                                      const std::vector<std::vector<CoRefiner::Seg>>& mySegs,
                                      const std::vector<std::vector<uint32_t>>& myExtra,
                                      const std::vector<uint8_t>& myRef,
                                      const std::unordered_map<uint32_t, std::vector<uint32_t>>& copMap,
                                      bool isSideA, bool wantIn, bool flipOut) {
            struct LSub { uint32_t v[3]; uint32_t locT; uint16_t mId; int8_t cop; bool wasRef; };
            std::vector<LSub> subs;
            subs.reserve(myM.triCount() * 2 + 64);
            FlatHash64 seamSet;
            seamSet.init(myM.triCount() * 2 + 64);
            std::vector<uint32_t> subTris;
            for (size_t t = 0; t < myM.triCount(); ++t) {
                uint32_t baseV[3] = {myM.tris[3*t], myM.tris[3*t+1], myM.tris[3*t+2]};
                uint16_t mId = isSideA ? mat[nearIds[t]] : (bMat ? bMat[t] : 1);
                if (!myRef[t]) {
                    subs.push_back({{baseV[0], baseV[1], baseV[2]}, (uint32_t)t, mId, 0, false});
                    continue;
                }
                std::vector<uint64_t> triSeams;
                LocalTri2D::triangulate(pool, cr, baseV, mySegs[t], myExtra[t], otherM.tris, subTris, &triSeams);
                for (uint64_t sk : triSeams) seamSet.upsert(sk, 1) = 1;
                auto copIt = copMap.find((uint32_t)t);
                int uA = 0, vA_ = 1;
                if (copIt != copMap.end()) CoRefiner::dominantAxes(pool, baseV[0], baseV[1], baseV[2], uA, vA_);
                for (size_t s = 0; s < subTris.size(); s += 3) {
                    uint32_t sv[3] = {subTris[s], subTris[s+1], subTris[s+2]};
                    int8_t cs = 0;
                    if (copIt != copMap.end()) {
                        const ExactPt& p0 = pool[sv[0]]; const ExactPt& p1 = pool[sv[1]]; const ExactPt& p2 = pool[sv[2]];
                        uint32_t tmpC = pool.push(ExactPt::fromExplicit((p0.x+p1.x+p2.x)/3.0, (p0.y+p1.y+p2.y)/3.0, (p0.z+p1.z+p2.z)/3.0));
                        for (uint32_t ot : copIt->second) {
                            uint32_t ov[3] = {otherM.tris[3*ot], otherM.tris[3*ot+1], otherM.tris[3*ot+2]};
                            if (cr.ptInTri2D(tmpC, ov[0], ov[1], ov[2], uA, vA_)) {
                                bool sameDir = triNormalDot(baseV, ov) > 0.0;
                                bool keep = isSideA ? ((op == 0) ? (!sameDir) : sameDir) : false;
                                cs = keep ? 1 : -1;
                                break;
                            }
                        }
                        pool.pop();
                    }
                    subs.push_back({{sv[0], sv[1], sv[2]}, (uint32_t)t, mId, cs, true});
                }
            }
            size_t nS = subs.size();
            std::vector<int32_t> adj(nS * 3, -1);
            FlatHash64 eMap;
            eMap.init(nS * 3 + 64);
            for (size_t i = 0; i < nS; ++i) {
                if (subs[i].cop != 0) continue;
                for (int e = 0; e < 3; ++e) {
                    uint64_t ek = LocalTri2D::edgeKey(subs[i].v[e], subs[i].v[(e+1)%3]);
                    if (seamSet.find(ek) != nullptr) continue;
                    int32_t& slot = eMap.upsert(ek, -1);
                    if (slot == -1) slot = (int32_t)(i * 3 + (size_t)e);
                    else if (slot >= 0) {
                        int32_t pt = slot / 3, pe = slot % 3;
                        adj[i * 3 + (size_t)e] = pt;
                        adj[(size_t)pt * 3 + (size_t)pe] = (int32_t)i;
                        slot = -2;
                    }
                }
            }
            std::vector<uint8_t> vis(nS, 0);
            std::vector<uint32_t> q; q.reserve(nS);
            for (size_t i = 0; i < nS; ++i) {
                if (vis[i]) continue;
                if (subs[i].cop != 0) {
                    vis[i] = 1;
                    if (isSideA && subs[i].wasRef) {}
                    if (subs[i].cop == 1) {
                        uint32_t a = subs[i].v[0], b = flipOut ? subs[i].v[2] : subs[i].v[1], c = flipOut ? subs[i].v[1] : subs[i].v[2];
                        toAppend.push_back({{a, b, c}, subs[i].mId});
                    }
                    continue;
                }
                q.clear(); q.push_back((uint32_t)i); vis[i] = 1;
                size_t bestI = i; double bestA2 = -1.0;
                for (size_t qi = 0; qi < q.size(); ++qi) {
                    uint32_t cur = q[qi];
                    const ExactPt& pa = pool[subs[cur].v[0]]; const ExactPt& pb = pool[subs[cur].v[1]]; const ExactPt& pc = pool[subs[cur].v[2]];
                    double ux = pb.x-pa.x, uy = pb.y-pa.y, uz = pb.z-pa.z;
                    double vx = pc.x-pa.x, vy = pc.y-pa.y, vz = pc.z-pa.z;
                    double nx = uy*vz-uz*vy, ny = uz*vx-ux*vz, nz = ux*vy-uy*vx;
                    double a2 = nx*nx + ny*ny + nz*nz;
                    if (a2 > bestA2) { bestA2 = a2; bestI = cur; }
                    for (int e = 0; e < 3; ++e) {
                        int32_t nb = adj[(size_t)cur * 3 + (size_t)e];
                        if (nb >= 0 && !vis[(size_t)nb]) { vis[(size_t)nb] = 1; q.push_back((uint32_t)nb); }
                    }
                }
                const ExactPt& p0 = pool[subs[bestI].v[0]]; const ExactPt& p1 = pool[subs[bestI].v[1]]; const ExactPt& p2 = pool[subs[bestI].v[2]];
                double cx = (p0.x+p1.x+p2.x)/3.0, cy = (p0.y+p1.y+p2.y)/3.0, cz = (p0.z+p1.z+p2.z)/3.0;
                bool inside = isSideA ? ApexBoolean::isPointInsideQBVH4(mB, pool, cx, cy, cz) : isPointInsideGrid(cx, cy, cz);
                bool keep = (inside == wantIn);
                for (uint32_t idx_ : q) {
                    if (isSideA) {
                        if (!subs[idx_].wasRef) {
                            if (!keep) diff.deadTriIds.push_back(nearIds[subs[idx_].locT]);
                        } else if (keep) {
                            toAppend.push_back({{subs[idx_].v[0], subs[idx_].v[1], subs[idx_].v[2]}, subs[idx_].mId});
                        }
                    } else if (keep) {
                        uint32_t a = subs[idx_].v[0], b = flipOut ? subs[idx_].v[2] : subs[idx_].v[1], c = flipOut ? subs[idx_].v[1] : subs[idx_].v[2];
                        toAppend.push_back({{a, b, c}, subs[idx_].mId});
                    }
                }
            }
            if (isSideA) {
                for (size_t t = 0; t < myM.triCount(); ++t) {
                    if (myRef[t]) diff.deadTriIds.push_back(nearIds[t]);
                }
            }
        };
        classifyLocalFlood(locA, mB, cr.segsA, extraA, refA, copAtoB, true, false, false);
        classifyLocalFlood(mB, locA, cr.segsB, extraB, refB, copBtoA, false, (op == 0), (op == 0));
        for (uint32_t gTid : diff.deadTriIds) {
            alive[gTid] = 0;
            idx[3*gTid] = idx[3*gTid+1] = idx[3*gTid+2] = 0;
            aliveCount--;
        }

        diff.appendVertStart = (uint32_t)(posD.size() / 3);
        diff.appendTriStart = (uint32_t)alive.size();
        for (const auto& nt : toAppend) {
            const ExactPt& p0 = pool[nt.v[0]]; const ExactPt& p1 = pool[nt.v[1]]; const ExactPt& p2 = pool[nt.v[2]];
            uint32_t a = internSessionVert(p0.x, p0.y, p0.z, 0.0f, 0.0f);
            uint32_t b = internSessionVert(p1.x, p1.y, p1.z, 0.0f, 0.0f);
            uint32_t c = internSessionVert(p2.x, p2.y, p2.z, 0.0f, 0.0f);
            if (a != b && b != c && c != a) appendTriRaw(a, b, c, nt.mId);
        }
        diff.appendVertCount = (uint32_t)(posD.size() / 3) - diff.appendVertStart;
        diff.appendTriCount = (uint32_t)alive.size() - diff.appendTriStart;
        return aliveCount;
    }

    void compactToFloatMesh(ApexOutMesh& out) const {
        out.clear();
        size_t nV = posD.size() / 3;
        size_t nT = alive.size();
        if (!aliveCount || !nV) return;
        std::vector<int32_t> remap(nV, -1);
        FlatHash64 f32Map;
        f32Map.init(nV + 64);
        out.pos.reserve(nV * 3);
        out.uv.reserve(nV * 2);
        out.idx.reserve((size_t)aliveCount * 3);
        out.mat.reserve((size_t)aliveCount);
        auto getV = [&](uint32_t vid) -> uint32_t {
            if (remap[vid] >= 0) return (uint32_t)remap[vid];
            float fx = (float)posD[3*vid], fy = (float)posD[3*vid+1], fz = (float)posD[3*vid+2];
            if (fx == 0.0f) fx = 0.0f;
            if (fy == 0.0f) fy = 0.0f;
            if (fz == 0.0f) fz = 0.0f;
            uint32_t ux, uy, uz;
            std::memcpy(&ux, &fx, 4); std::memcpy(&uy, &fy, 4); std::memcpy(&uz, &fz, 4);
            uint64_t fk = apexMix64(ux) ^ apexMix64((uint64_t)uy + 0x9e3779b97f4a7c15ULL) ^ apexMix64((uint64_t)uz + 0xbf58476d1ce4e5b9ULL);
            int32_t* f = f32Map.find(fk);
            if (f) { remap[vid] = *f; return (uint32_t)*f; }
            uint32_t nid = (uint32_t)(out.pos.size() / 3);
            out.pos.push_back(fx); out.pos.push_back(fy); out.pos.push_back(fz);
            out.uv.push_back(uv[2*vid]); out.uv.push_back(uv[2*vid+1]);
            f32Map.upsert(fk, (int32_t)nid) = (int32_t)nid;
            remap[vid] = (int32_t)nid;
            return nid;
        };
        for (size_t t = 0; t < nT; ++t) {
            if (!alive[t]) continue;
            uint32_t a = getV(idx[3*t]), b = getV(idx[3*t+1]), c = getV(idx[3*t+2]);
            if (a != b && b != c && c != a) {
                out.idx.push_back(a); out.idx.push_back(b); out.idx.push_back(c);
                out.mat.push_back(mat[t]);
            }
        }
        size_t oT = out.idx.size() / 3;
        size_t oV = out.pos.size() / 3;
        if (oT >= 2 && oV > 0) {
            std::vector<uint32_t> deg(oV + 1, 0);
            for (size_t t = 0; t < oT; ++t) deg[std::min({out.idx[3*t], out.idx[3*t+1], out.idx[3*t+2]}) + 1]++;
            for (size_t i = 1; i <= oV; ++i) deg[i] += deg[i - 1];
            std::vector<uint64_t> tKey(oT); std::vector<uint32_t> tId(oT); std::vector<uint32_t> cur = deg;
            for (size_t t = 0; t < oT; ++t) {
                uint32_t sv[3] = {out.idx[3*t], out.idx[3*t+1], out.idx[3*t+2]};
                if (sv[0] > sv[1]) std::swap(sv[0], sv[1]);
                if (sv[1] > sv[2]) std::swap(sv[1], sv[2]);
                if (sv[0] > sv[1]) std::swap(sv[0], sv[1]);
                uint32_t p_ = cur[sv[0]]++;
                tKey[p_] = ((uint64_t)sv[1] << 32) | sv[2];
                tId[p_] = (uint32_t)t;
            }
            std::vector<uint8_t> dead(oT, 0); bool anyDead = false;
            for (size_t u = 0; u < oV; ++u) {
                for (uint32_t pi = deg[u]; pi < deg[u + 1]; ++pi) {
                    if (dead[tId[pi]]) continue;
                    for (uint32_t qi = pi + 1; qi < deg[u + 1]; ++qi) {
                        if (tKey[qi] == tKey[pi] && !dead[tId[qi]]) { dead[tId[pi]] = 1; dead[tId[qi]] = 1; anyDead = true; break; }
                    }
                }
            }
            if (anyDead) {
                size_t w = 0;
                for (size_t t = 0; t < oT; ++t) {
                    if (dead[t]) continue;
                    out.idx[3*w] = out.idx[3*t]; out.idx[3*w+1] = out.idx[3*t+1]; out.idx[3*w+2] = out.idx[3*t+2];
                    out.mat[w] = out.mat[t]; w++;
                }
                out.idx.resize(w * 3); out.mat.resize(w);
            }
        }
    }

    void compactAndFinish(ApexOutMesh& out) {
        compactToFloatMesh(out);
        clear();
    }
};

}

namespace qorcut_runtime {

using namespace qorcut_apex;

static std::vector<float>    g_aPos, g_aNrm, g_aUV;
static std::vector<double>   g_aPos64;
static std::vector<uint32_t> g_aIdx;

static std::vector<float>    g_bPos, g_bNrm, g_bUV;
static std::vector<double>   g_bPos64;
static std::vector<uint32_t> g_bIdx;

static std::vector<float>    g_outVPos, g_outVNrm, g_outVUV;
static std::vector<uint32_t> g_outIdx;
static std::vector<uint8_t>  g_outIMat;
static std::vector<uint32_t> g_patchRemoved;

static int32_t  g_outVerts = 0;
static int32_t  g_outITris = 0;
static int32_t  g_lastWatertight = 1;
static double   g_lastOrigin[3] = {0.0, 0.0, 0.0};
static float    g_sessCreaseDeg = 18.0f;
static bool     g_sessHasLazy = false;
static std::vector<float>    g_lazyPos, g_lazyUV;
static std::vector<uint32_t> g_lazyIdx;
static std::vector<uint16_t> g_lazyMat;

static ApexLiveSession g_sess;
static ApexLiveSession g_cacheSess;
static bool g_cacheActive = false;

static void clearOut() {
    g_outVPos.clear(); g_outVNrm.clear(); g_outVUV.clear();
    g_outIdx.clear(); g_outIMat.clear();
    g_outVerts = 0; g_outITris = 0;
}

static void releaseAll() {
    g_sess.clear();
    g_cacheSess.clear();
    g_cacheActive = false;
    g_sessHasLazy = false;
    std::vector<float>().swap(g_lazyPos);
    std::vector<float>().swap(g_lazyUV);
    std::vector<uint32_t>().swap(g_lazyIdx);
    std::vector<uint16_t>().swap(g_lazyMat);
    std::vector<float>().swap(g_aPos); std::vector<float>().swap(g_aNrm); std::vector<float>().swap(g_aUV);
    std::vector<double>().swap(g_aPos64); std::vector<uint32_t>().swap(g_aIdx);
    std::vector<float>().swap(g_bPos); std::vector<float>().swap(g_bNrm); std::vector<float>().swap(g_bUV);
    std::vector<double>().swap(g_bPos64); std::vector<uint32_t>().swap(g_bIdx);
    std::vector<float>().swap(g_outVPos); std::vector<float>().swap(g_outVNrm); std::vector<float>().swap(g_outVUV);
    std::vector<uint32_t>().swap(g_outIdx); std::vector<uint8_t>().swap(g_outIMat);
    std::vector<uint32_t>().swap(g_patchRemoved);
    g_outVerts = 0; g_outITris = 0;
}

static int32_t finalizeToOutput(const ApexOutMesh& raw, float creaseDeg, bool centerOrigin = true) {
    clearOut();
    int32_t nT = (int32_t)(raw.idx.size() / 3);
    int32_t nV = (int32_t)(raw.pos.size() / 3);
    if (nT < 1 || nV < 3) {
        g_lastWatertight = 1;
        return 0;
    }
    double ox = 0.0, oy = 0.0, oz = 0.0;
    if (centerOrigin) {
        double x0 = 1e30, y0 = 1e30, z0 = 1e30, x1 = -1e30, y1 = -1e30, z1 = -1e30;
        for (int32_t i = 0; i < nV; ++i) {
            double x = raw.pos[3*i], y = raw.pos[3*i+1], z = raw.pos[3*i+2];
            if (x < x0) x0 = x;
            if (x > x1) x1 = x;
            if (y < y0) y0 = y;
            if (y > y1) y1 = y;
            if (z < z0) z0 = z;
            if (z > z1) z1 = z;
        }
        ox = 0.5 * (x0 + x1); oy = 0.5 * (y0 + y1); oz = 0.5 * (z0 + z1);
    }
    g_lastOrigin[0] = ox; g_lastOrigin[1] = oy; g_lastOrigin[2] = oz;

    float cosCrease = std::cos(creaseDeg * 0.017453292519943295f);
    std::vector<float> triNrm((size_t)nT * 3);
    std::vector<float> vSumNrm((size_t)nV * 3, 0.0f);
    std::vector<float> vRefNrm((size_t)nV * 3, 0.0f);
    std::vector<uint8_t> vState((size_t)nV, 0);
    std::vector<uint32_t> hardDeg((size_t)nV + 1, 0);
    int32_t hardVerts = 0;
    for (int32_t t = 0; t < nT; ++t) {
        uint32_t a = raw.idx[3*t], b = raw.idx[3*t+1], c = raw.idx[3*t+2];
        float ax = raw.pos[3*a], ay = raw.pos[3*a+1], az = raw.pos[3*a+2];
        float e1x = raw.pos[3*b]-ax, e1y = raw.pos[3*b+1]-ay, e1z = raw.pos[3*b+2]-az;
        float e2x = raw.pos[3*c]-ax, e2y = raw.pos[3*c+1]-ay, e2z = raw.pos[3*c+2]-az;
        float nx = e1y*e2z - e1z*e2y, ny = e1z*e2x - e1x*e2z, nz = e1x*e2y - e1y*e2x;
        float nl = std::sqrt(nx*nx + ny*ny + nz*nz);
        if (nl > 1e-12f) { float inv = 1.0f / nl; nx *= inv; ny *= inv; nz *= inv; } else { nx = 0.0f; ny = 1.0f; nz = 0.0f; }
        triNrm[3*t] = nx; triNrm[3*t+1] = ny; triNrm[3*t+2] = nz;
        uint32_t vs[3] = {a, b, c};
        for (int k = 0; k < 3; ++k) {
            uint32_t v = vs[k];
            vSumNrm[3*v] += nx; vSumNrm[3*v+1] += ny; vSumNrm[3*v+2] += nz;
            if (vState[v] == 0) {
                vRefNrm[3*v] = nx; vRefNrm[3*v+1] = ny; vRefNrm[3*v+2] = nz;
                vState[v] = 1;
            } else if (vState[v] == 1) {
                float d = nx * vRefNrm[3*v] + ny * vRefNrm[3*v+1] + nz * vRefNrm[3*v+2];
                if (d < cosCrease) { vState[v] = 2; hardVerts++; }
            }
        }
    }
    std::vector<uint32_t> vList;
    if (hardVerts > 0) {
        for (int32_t t = 0; t < nT; ++t) {
            uint32_t a = raw.idx[3*t], b = raw.idx[3*t+1], c = raw.idx[3*t+2];
            if (vState[a] == 2) hardDeg[a + 1]++;
            if (vState[b] == 2) hardDeg[b + 1]++;
            if (vState[c] == 2) hardDeg[c + 1]++;
        }
        for (int32_t i = 1; i <= nV; ++i) hardDeg[i] += hardDeg[i - 1];
        vList.resize((size_t)hardDeg[nV]);
        std::vector<uint32_t> vCur = hardDeg;
        for (int32_t t = 0; t < nT; ++t) {
            uint32_t a = raw.idx[3*t], b = raw.idx[3*t+1], c = raw.idx[3*t+2];
            if (vState[a] == 2) vList[vCur[a]++] = (uint32_t)t;
            if (vState[b] == 2) vList[vCur[b]++] = (uint32_t)t;
            if (vState[c] == 2) vList[vCur[c]++] = (uint32_t)t;
        }
    }

    bool hasUV = (raw.uv.size() == (size_t)nV * 2);
    g_outVPos.reserve((size_t)(nV + hardVerts * 2) * 3);
    g_outVNrm.reserve((size_t)(nV + hardVerts * 2) * 3);
    g_outVUV.reserve((size_t)(nV + hardVerts * 2) * 2);
    g_outIdx.resize((size_t)nT * 3);
    g_outIMat.resize((size_t)nT);
    for (int32_t t = 0; t < nT; ++t) {
        g_outIMat[t] = (t < (int32_t)raw.mat.size()) ? (uint8_t)(raw.mat[t] & 0xFFu) : 0;
    }

    std::vector<int32_t> smoothId((size_t)nV, -1);
    float fox = (float)ox, foy = (float)oy, foz = (float)oz;
    for (int32_t t = 0; t < nT; ++t) {
        float fnx = triNrm[3*t], fny = triNrm[3*t+1], fnz = triNrm[3*t+2];
        for (int k = 0; k < 3; ++k) {
            uint32_t v = raw.idx[3*t + k];
            if (vState[v] != 2) {
                int32_t sid = smoothId[v];
                if (sid >= 0) {
                    g_outIdx[3*t + k] = (uint32_t)sid;
                    continue;
                }
                float sx = vSumNrm[3*v], sy = vSumNrm[3*v+1], sz = vSumNrm[3*v+2];
                float sl = std::sqrt(sx*sx + sy*sy + sz*sz);
                if (sl > 1e-12f) { float inv = 1.0f / sl; sx *= inv; sy *= inv; sz *= inv; } else { sx = fnx; sy = fny; sz = fnz; }
                uint32_t outVId = (uint32_t)(g_outVPos.size() / 3);
                float px = raw.pos[3*v] - fox, py = raw.pos[3*v+1] - foy, pz = raw.pos[3*v+2] - foz;
                g_outVPos.push_back(px); g_outVPos.push_back(py); g_outVPos.push_back(pz);
                g_outVNrm.push_back(sx); g_outVNrm.push_back(sy); g_outVNrm.push_back(sz);
                if (hasUV && (raw.uv[2*v] != 0.0f || raw.uv[2*v+1] != 0.0f)) {
                    g_outVUV.push_back(raw.uv[2*v]); g_outVUV.push_back(raw.uv[2*v+1]);
                } else {
                    float ax = std::fabs(fnx), ay = std::fabs(fny), az = std::fabs(fnz);
                    if (ax >= ay && ax >= az) { g_outVUV.push_back(0.5f * py + 0.5f); g_outVUV.push_back(0.5f * pz + 0.5f); }
                    else if (ay >= az)        { g_outVUV.push_back(0.5f * px + 0.5f); g_outVUV.push_back(0.5f * pz + 0.5f); }
                    else                      { g_outVUV.push_back(0.5f * px + 0.5f); g_outVUV.push_back(0.5f * py + 0.5f); }
                }
                smoothId[v] = (int32_t)outVId;
                g_outIdx[3*t + k] = outVId;
                continue;
            }
            float sx = fnx, sy = fny, sz = fnz;
            for (uint32_t _k = hardDeg[v]; _k < hardDeg[v + 1]; ++_k) {
                uint32_t nb = vList[_k];
                if ((int32_t)nb == t) continue;
                float d = fnx*triNrm[3*nb] + fny*triNrm[3*nb+1] + fnz*triNrm[3*nb+2];
                if (d >= cosCrease) { sx += triNrm[3*nb]; sy += triNrm[3*nb+1]; sz += triNrm[3*nb+2]; }
            }
            float sl = std::sqrt(sx*sx + sy*sy + sz*sz);
            if (sl > 1e-12f) { float inv = 1.0f / sl; sx *= inv; sy *= inv; sz *= inv; } else { sx = fnx; sy = fny; sz = fnz; }
            uint32_t outVId = (uint32_t)(g_outVPos.size() / 3);
            float px = raw.pos[3*v] - fox, py = raw.pos[3*v+1] - foy, pz = raw.pos[3*v+2] - foz;
            g_outVPos.push_back(px); g_outVPos.push_back(py); g_outVPos.push_back(pz);
            g_outVNrm.push_back(sx); g_outVNrm.push_back(sy); g_outVNrm.push_back(sz);
            if (hasUV && (raw.uv[2*v] != 0.0f || raw.uv[2*v+1] != 0.0f)) {
                g_outVUV.push_back(raw.uv[2*v]); g_outVUV.push_back(raw.uv[2*v+1]);
            } else {
                float ax = std::fabs(fnx), ay = std::fabs(fny), az = std::fabs(fnz);
                if (ax >= ay && ax >= az) { g_outVUV.push_back(0.5f * py + 0.5f); g_outVUV.push_back(0.5f * pz + 0.5f); }
                else if (ay >= az)        { g_outVUV.push_back(0.5f * px + 0.5f); g_outVUV.push_back(0.5f * pz + 0.5f); }
                else                      { g_outVUV.push_back(0.5f * px + 0.5f); g_outVUV.push_back(0.5f * py + 0.5f); }
            }
            g_outIdx[3*t + k] = outVId;
        }
    }
    g_outVerts = (int32_t)(g_outVPos.size() / 3);
    g_outITris = nT;
    g_lastWatertight = 1;
    return nT;
}

}

QORCUT_EXPORT int32_t   qorcut_version_code()      { return 8200; }
QORCUT_EXPORT int32_t   qorcut_max_in_tris()       { return 2000000; }
QORCUT_EXPORT void      qorcut_set_max_threads(int32_t n) { (void)n; }

QORCUT_EXPORT uint32_t  qorcut_arena_bytes() {
    size_t tot = qorcut_runtime::g_sess.memoryBytes() + qorcut_runtime::g_cacheSess.memoryBytes();
    tot += qorcut_runtime::g_aPos.capacity() * sizeof(float) + qorcut_runtime::g_bPos.capacity() * sizeof(float);
    tot += qorcut_runtime::g_outVPos.capacity() * sizeof(float) + qorcut_runtime::g_outIdx.capacity() * sizeof(uint32_t);
    return (uint32_t)tot;
}

QORCUT_EXPORT void      qorcut_release_excess() {
    qorcut_runtime::releaseAll();
}

QORCUT_EXPORT int32_t   qorcut_reserve_indexed(int32_t vA, int32_t tA, int32_t vB, int32_t tB) {
    if (vA > 0) {
        qorcut_runtime::g_aPos.resize((size_t)vA * 3);
        qorcut_runtime::g_aNrm.resize((size_t)vA * 3);
        qorcut_runtime::g_aUV.resize((size_t)vA * 2);
    }
    if (tA > 0) qorcut_runtime::g_aIdx.resize((size_t)tA * 3);
    if (vB > 0) {
        qorcut_runtime::g_bPos.resize((size_t)vB * 3);
        qorcut_runtime::g_bNrm.resize((size_t)vB * 3);
        qorcut_runtime::g_bUV.resize((size_t)vB * 2);
    }
    if (tB > 0) qorcut_runtime::g_bIdx.resize((size_t)tB * 3);
    return 1;
}

QORCUT_EXPORT int32_t   qorcut_reserve_indexed_f64(int32_t vA, int32_t tA, int32_t vB, int32_t tB) {
    qorcut_reserve_indexed(vA, tA, vB, tB);
    if (vA > 0) qorcut_runtime::g_aPos64.resize((size_t)vA * 3);
    if (vB > 0) qorcut_runtime::g_bPos64.resize((size_t)vB * 3);
    return 1;
}

QORCUT_EXPORT float*    qorcut_idx_a_vpos()     { return qorcut_runtime::g_aPos.data(); }
QORCUT_EXPORT double*   qorcut_idx_a_vpos_f64() { return qorcut_runtime::g_aPos64.data(); }
QORCUT_EXPORT float*    qorcut_idx_a_vnrm()     { return qorcut_runtime::g_aNrm.data(); }
QORCUT_EXPORT float*    qorcut_idx_a_vuv()      { return qorcut_runtime::g_aUV.data(); }
QORCUT_EXPORT uint32_t* qorcut_idx_a_idx()      { return qorcut_runtime::g_aIdx.data(); }

QORCUT_EXPORT float*    qorcut_idx_b_vpos()     { return qorcut_runtime::g_bPos.data(); }
QORCUT_EXPORT double*   qorcut_idx_b_vpos_f64() { return qorcut_runtime::g_bPos64.data(); }
QORCUT_EXPORT float*    qorcut_idx_b_vnrm()     { return qorcut_runtime::g_bNrm.data(); }
QORCUT_EXPORT float*    qorcut_idx_b_vuv()      { return qorcut_runtime::g_bUV.data(); }
QORCUT_EXPORT uint32_t* qorcut_idx_b_idx()      { return qorcut_runtime::g_bIdx.data(); }

QORCUT_EXPORT float*    qorcut_out_vpos()       { return qorcut_runtime::g_outVPos.data(); }
QORCUT_EXPORT float*    qorcut_out_vnrm()       { return qorcut_runtime::g_outVNrm.data(); }
QORCUT_EXPORT float*    qorcut_out_vuv()        { return qorcut_runtime::g_outVUV.data(); }
QORCUT_EXPORT uint32_t* qorcut_out_idx()        { return qorcut_runtime::g_outIdx.data(); }
QORCUT_EXPORT uint8_t*  qorcut_out_imat()       { return qorcut_runtime::g_outIMat.data(); }
QORCUT_EXPORT int32_t   qorcut_out_verts()      { return qorcut_runtime::g_outVerts; }
QORCUT_EXPORT int32_t   qorcut_last_watertight(){ return qorcut_runtime::g_lastWatertight; }
QORCUT_EXPORT double    qorcut_last_origin_x()  { return qorcut_runtime::g_lastOrigin[0]; }
QORCUT_EXPORT double    qorcut_last_origin_y()  { return qorcut_runtime::g_lastOrigin[1]; }
QORCUT_EXPORT double    qorcut_last_origin_z()  { return qorcut_runtime::g_lastOrigin[2]; }


namespace qorcut_plane {

struct Int256 {
    uint64_t w[4];
    static inline Int256 fromI64(int64_t v) {
        uint64_t ext = (v < 0) ? ~0ULL : 0ULL;
        return {{(uint64_t)v, ext, ext, ext}};
    }
    inline bool isNeg() const { return (w[3] >> 63) != 0; }
    inline bool isZero() const { return (w[0] | w[1] | w[2] | w[3]) == 0; }
    inline int sign() const { return isZero() ? 0 : (isNeg() ? -1 : 1); }
    inline double toDoublePos() const {
        constexpr double P64  = 18446744073709551616.0;
        constexpr double P128 = P64 * P64;
        constexpr double P192 = P128 * P64;
        return (double)w[0] + (double)w[1] * P64 + (double)w[2] * P128 + (double)w[3] * P192;
    }
    inline double toDouble() const {
        if (isNeg()) return -negate().toDoublePos();
        return toDoublePos();
    }
    inline Int256 negate() const {
        Int256 r;
        unsigned __int128 c = 1;
        for (int i = 0; i < 4; ++i) {
            c += (unsigned __int128)(~w[i]);
            r.w[i] = (uint64_t)c;
            c >>= 64;
        }
        return r;
    }
    static inline Int256 add(const Int256& a, const Int256& b) {
        Int256 r;
        unsigned __int128 c = 0;
        for (int i = 0; i < 4; ++i) {
            c = c + (unsigned __int128)a.w[i] + (unsigned __int128)b.w[i];
            r.w[i] = (uint64_t)c;
            c >>= 64;
        }
        return r;
    }
    static inline Int256 mulI128I64(__int128 a, int64_t b) {
        bool neg = (a < 0) ^ (b < 0);
        unsigned __int128 ua = (a < 0) ? (unsigned __int128)(-(a + 1)) + 1 : (unsigned __int128)a;
        uint64_t ub = (b < 0) ? (uint64_t)(-(b + 1)) + 1 : (uint64_t)b;
        uint64_t a0 = (uint64_t)ua, a1 = (uint64_t)(ua >> 64);
        unsigned __int128 p0 = (unsigned __int128)a0 * ub;
        unsigned __int128 p1 = (unsigned __int128)a1 * ub + (p0 >> 64);
        Int256 r{{(uint64_t)p0, (uint64_t)p1, (uint64_t)(p1 >> 64), 0ULL}};
        return neg ? r.negate() : r;
    }
    static inline Int256 mulI128I128(__int128 a, __int128 b) {
        bool neg = (a < 0) ^ (b < 0);
        unsigned __int128 ua = (a < 0) ? (unsigned __int128)(-(a + 1)) + 1 : (unsigned __int128)a;
        unsigned __int128 ub = (b < 0) ? (unsigned __int128)(-(b + 1)) + 1 : (unsigned __int128)b;
        uint64_t a0 = (uint64_t)ua, a1 = (uint64_t)(ua >> 64);
        uint64_t b0 = (uint64_t)ub, b1 = (uint64_t)(ub >> 64);
        unsigned __int128 p00 = (unsigned __int128)a0 * b0;
        unsigned __int128 p01 = (unsigned __int128)a0 * b1;
        unsigned __int128 p10 = (unsigned __int128)a1 * b0;
        unsigned __int128 p11 = (unsigned __int128)a1 * b1;
        uint64_t r0 = (uint64_t)p00;
        unsigned __int128 mid = (p00 >> 64) + (uint64_t)p01 + (uint64_t)p10;
        uint64_t r1 = (uint64_t)mid;
        unsigned __int128 hi = (mid >> 64) + (p01 >> 64) + (p10 >> 64) + (uint64_t)p11;
        uint64_t r2 = (uint64_t)hi;
        uint64_t r3 = (uint64_t)((hi >> 64) + (p11 >> 64));
        Int256 r{{r0, r1, r2, r3}};
        return neg ? r.negate() : r;
    }
    static inline Int256 mul256I64(const Int256& a, int64_t b) {
        bool neg = a.isNeg() ^ (b < 0);
        Int256 ua = a.isNeg() ? a.negate() : a;
        uint64_t ub = (b < 0) ? (uint64_t)(-(b + 1)) + 1 : (uint64_t)b;
        Int256 r;
        unsigned __int128 c = 0;
        for (int i = 0; i < 4; ++i) {
            unsigned __int128 p = (unsigned __int128)ua.w[i] * ub + c;
            r.w[i] = (uint64_t)p;
            c = p >> 64;
        }
        return neg ? r.negate() : r;
    }
    static inline Int256 mul256I128(const Int256& a, __int128 b) {
        bool neg = a.isNeg() ^ (b < 0);
        Int256 ua = a.isNeg() ? a.negate() : a;
        unsigned __int128 ub = (b < 0) ? (unsigned __int128)(-(b + 1)) + 1 : (unsigned __int128)b;
        uint64_t b0 = (uint64_t)ub, b1 = (uint64_t)(ub >> 64);
        Int256 r{{0, 0, 0, 0}};
        unsigned __int128 c = 0;
        for (int i = 0; i < 4; ++i) {
            unsigned __int128 p = (unsigned __int128)ua.w[i] * b0 + c;
            r.w[i] = (uint64_t)p;
            c = p >> 64;
        }
        if (b1 != 0) {
            c = 0;
            for (int i = 0; i < 3; ++i) {
                unsigned __int128 p = (unsigned __int128)ua.w[i] * b1 + (unsigned __int128)r.w[i + 1] + c;
                r.w[i + 1] = (uint64_t)p;
                c = p >> 64;
            }
        }
        return neg ? r.negate() : r;
    }
};

struct IPos26 { int32_t x, y, z; };

struct Plane26 {
    int64_t nx, ny, nz;
    __int128 d;
    double fnx, fny, fnz, fd;
    static inline Plane26 fromTri(IPos26 a, IPos26 b, IPos26 c) {
        int64_t ux = (int64_t)b.x - a.x, uy = (int64_t)b.y - a.y, uz = (int64_t)b.z - a.z;
        int64_t vx = (int64_t)c.x - a.x, vy = (int64_t)c.y - a.y, vz = (int64_t)c.z - a.z;
        Plane26 p;
        p.nx = uy * vz - uz * vy;
        p.ny = uz * vx - ux * vz;
        p.nz = ux * vy - uy * vx;
        p.d = -((__int128)p.nx * a.x + (__int128)p.ny * a.y + (__int128)p.nz * a.z);
        p.fnx = (double)p.nx; p.fny = (double)p.ny; p.fnz = (double)p.nz; p.fd = (double)p.d;
        return p;
    }
    inline int classifyPos(IPos26 q) const {
        __int128 v = (__int128)nx * q.x + (__int128)ny * q.y + (__int128)nz * q.z + d;
        return (v > 0) ? 1 : ((v < 0) ? -1 : 0);
    }
};

struct HPoint256 {
    Int256 x, y, z, w;
    double fx, fy, fz, err;
    bool valid;
};

static inline HPoint256 intersectPlanes(const Plane26& p0, const Plane26& p1, const Plane26& p2) {
    HPoint256 hp;
    __int128 c12x = (__int128)p1.ny * p2.nz - (__int128)p1.nz * p2.ny;
    __int128 c12y = (__int128)p1.nz * p2.nx - (__int128)p1.nx * p2.nz;
    __int128 c12z = (__int128)p1.nx * p2.ny - (__int128)p1.ny * p2.nx;
    hp.w = Int256::add(Int256::add(Int256::mulI128I64(c12x, p0.nx), Int256::mulI128I64(c12y, p0.ny)), Int256::mulI128I64(c12z, p0.nz));
    if (hp.w.isZero()) { hp.valid = false; return hp; }
    __int128 c20x = (__int128)p2.ny * p0.nz - (__int128)p2.nz * p0.ny;
    __int128 c20y = (__int128)p2.nz * p0.nx - (__int128)p2.nx * p0.nz;
    __int128 c20z = (__int128)p2.nx * p0.ny - (__int128)p2.ny * p0.nx;
    __int128 c01x = (__int128)p0.ny * p1.nz - (__int128)p0.nz * p1.ny;
    __int128 c01y = (__int128)p0.nz * p1.nx - (__int128)p0.nx * p1.nz;
    __int128 c01z = (__int128)p0.nx * p1.ny - (__int128)p0.ny * p1.nx;
    hp.x = Int256::add(Int256::add(Int256::mulI128I128(c12x, -p0.d), Int256::mulI128I128(c20x, -p1.d)), Int256::mulI128I128(c01x, -p2.d));
    hp.y = Int256::add(Int256::add(Int256::mulI128I128(c12y, -p0.d), Int256::mulI128I128(c20y, -p1.d)), Int256::mulI128I128(c01y, -p2.d));
    hp.z = Int256::add(Int256::add(Int256::mulI128I128(c12z, -p0.d), Int256::mulI128I128(c20z, -p1.d)), Int256::mulI128I128(c01z, -p2.d));
    if (hp.w.isNeg()) { hp.x = hp.x.negate(); hp.y = hp.y.negate(); hp.z = hp.z.negate(); hp.w = hp.w.negate(); }
    double invW = 1.0 / hp.w.toDoublePos();
    hp.fx = hp.x.toDouble() * invW;
    hp.fy = hp.y.toDouble() * invW;
    hp.fz = hp.z.toDouble() * invW;
    hp.err = (std::fabs(hp.fx) + std::fabs(hp.fy) + std::fabs(hp.fz) + 1.0) * 1e-12;
    hp.valid = true;
    return hp;
}

static inline int classifyHPoint(const HPoint256& hp, const Plane26& s) {
    double fv = hp.fx * s.fnx + hp.fy * s.fny + hp.fz * s.fnz + s.fd;
    double bound = (std::fabs(hp.fx * s.fnx) + std::fabs(hp.fy * s.fny) + std::fabs(hp.fz * s.fnz) + std::fabs(s.fd)) * 1e-11
                 + hp.err * (std::fabs(s.fnx) + std::fabs(s.fny) + std::fabs(s.fnz));
    if (fv > bound) return 1;
    if (fv < -bound) return -1;
    Int256 sum = Int256::add(
        Int256::add(Int256::mul256I64(hp.x, s.nx), Int256::mul256I64(hp.y, s.ny)),
        Int256::add(Int256::mul256I64(hp.z, s.nz), Int256::mul256I128(hp.w, s.d))
    );
    return sum.sign();
}

struct AABBf {
    float minx, miny, minz, maxx, maxy, maxz;
    static inline AABBf empty() { return {1e30f, 1e30f, 1e30f, -1e30f, -1e30f, -1e30f}; }
    inline void expand(float x, float y, float z) {
        if (x < minx) minx = x;
        if (y < miny) miny = y;
        if (z < minz) minz = z;
        if (x > maxx) maxx = x;
        if (y > maxy) maxy = y;
        if (z > maxz) maxz = z;
    }
    inline void expand(const AABBf& o) {
        if (o.minx < minx) minx = o.minx;
        if (o.miny < miny) miny = o.miny;
        if (o.minz < minz) minz = o.minz;
        if (o.maxx > maxx) maxx = o.maxx;
        if (o.maxy > maxy) maxy = o.maxy;
        if (o.maxz > maxz) maxz = o.maxz;
    }
    inline bool overlaps(const AABBf& o) const {
        return !(maxx < o.minx || minx > o.maxx || maxy < o.miny || miny > o.maxy || maxz < o.minz || minz > o.maxz);
    }
    inline bool valid() const { return minx <= maxx && miny <= maxy && minz <= maxz; }
    static inline AABBf intersect(const AABBf& a, const AABBf& b) {
        return {std::max(a.minx, b.minx), std::max(a.miny, b.miny), std::max(a.minz, b.minz),
                std::min(a.maxx, b.maxx), std::min(a.maxy, b.maxy), std::min(a.maxz, b.maxz)};
    }
};

struct BVH4 {
    struct Node4 {
        float minx[4], miny[4], minz[4];
        float maxx[4], maxy[4], maxz[4];
        int32_t child[4];
    };
    struct Leaf { int32_t start, count; AABBf box; };
    std::vector<Node4> nodes;
    std::vector<Leaf> leaves;
    std::vector<int32_t> order;
    AABBf rootBox = AABBf::empty();
    int32_t rootRef = INT32_MIN;

    static inline uint32_t overlapMask4(const Node4& nd, const AABBf& q) {
#ifdef __wasm_simd128__
        v128_t qMinX = wasm_f32x4_splat(q.minx), qMaxX = wasm_f32x4_splat(q.maxx);
        v128_t qMinY = wasm_f32x4_splat(q.miny), qMaxY = wasm_f32x4_splat(q.maxy);
        v128_t qMinZ = wasm_f32x4_splat(q.minz), qMaxZ = wasm_f32x4_splat(q.maxz);
        v128_t cx = wasm_v128_and(wasm_f32x4_le(wasm_v128_load(nd.minx), qMaxX), wasm_f32x4_ge(wasm_v128_load(nd.maxx), qMinX));
        v128_t cy = wasm_v128_and(wasm_f32x4_le(wasm_v128_load(nd.miny), qMaxY), wasm_f32x4_ge(wasm_v128_load(nd.maxy), qMinY));
        v128_t cz = wasm_v128_and(wasm_f32x4_le(wasm_v128_load(nd.minz), qMaxZ), wasm_f32x4_ge(wasm_v128_load(nd.maxz), qMinZ));
        return (uint32_t)wasm_i32x4_bitmask(wasm_v128_and(wasm_v128_and(cx, cy), cz));
#else
        uint32_t m = 0;
        for (int k = 0; k < 4; ++k) {
            bool ok = (nd.minx[k] <= q.maxx) & (nd.maxx[k] >= q.minx) &
                      (nd.miny[k] <= q.maxy) & (nd.maxy[k] >= q.miny) &
                      (nd.minz[k] <= q.maxz) & (nd.maxz[k] >= q.minz);
            m |= (uint32_t)ok << k;
        }
        return m;
#endif
    }

    static inline uint32_t rayMask4(const Node4& nd, float px, float py, float pz, float ix, float iy, float iz) {
#ifdef __wasm_simd128__
        v128_t vpx = wasm_f32x4_splat(px), vpy = wasm_f32x4_splat(py), vpz = wasm_f32x4_splat(pz);
        v128_t vix = wasm_f32x4_splat(ix), viy = wasm_f32x4_splat(iy), viz = wasm_f32x4_splat(iz);
        v128_t tx1 = wasm_f32x4_mul(wasm_f32x4_sub(wasm_v128_load(nd.minx), vpx), vix);
        v128_t tx2 = wasm_f32x4_mul(wasm_f32x4_sub(wasm_v128_load(nd.maxx), vpx), vix);
        v128_t tmin = wasm_f32x4_min(tx1, tx2), tmax = wasm_f32x4_max(tx1, tx2);
        v128_t ty1 = wasm_f32x4_mul(wasm_f32x4_sub(wasm_v128_load(nd.miny), vpy), viy);
        v128_t ty2 = wasm_f32x4_mul(wasm_f32x4_sub(wasm_v128_load(nd.maxy), vpy), viy);
        tmin = wasm_f32x4_max(tmin, wasm_f32x4_min(ty1, ty2));
        tmax = wasm_f32x4_min(tmax, wasm_f32x4_max(ty1, ty2));
        v128_t tz1 = wasm_f32x4_mul(wasm_f32x4_sub(wasm_v128_load(nd.minz), vpz), viz);
        v128_t tz2 = wasm_f32x4_mul(wasm_f32x4_sub(wasm_v128_load(nd.maxz), vpz), viz);
        tmin = wasm_f32x4_max(tmin, wasm_f32x4_min(tz1, tz2));
        tmax = wasm_f32x4_min(tmax, wasm_f32x4_max(tz1, tz2));
        v128_t zero = wasm_f32x4_splat(-1.0f);
        v128_t hit = wasm_v128_and(wasm_f32x4_ge(tmax, zero), wasm_f32x4_ge(tmax, wasm_f32x4_sub(tmin, wasm_f32x4_splat(1.0f))));
        return (uint32_t)wasm_i32x4_bitmask(hit);
#else
        uint32_t m = 0;
        for (int k = 0; k < 4; ++k) {
            float tx1 = (nd.minx[k] - px) * ix, tx2 = (nd.maxx[k] - px) * ix;
            float tmin = std::min(tx1, tx2), tmax = std::max(tx1, tx2);
            float ty1 = (nd.miny[k] - py) * iy, ty2 = (nd.maxy[k] - py) * iy;
            tmin = std::max(tmin, std::min(ty1, ty2)); tmax = std::min(tmax, std::max(ty1, ty2));
            float tz1 = (nd.minz[k] - pz) * iz, tz2 = (nd.maxz[k] - pz) * iz;
            tmin = std::max(tmin, std::min(tz1, tz2)); tmax = std::min(tmax, std::max(tz1, tz2));
            if (tmax >= -1.0f && tmax >= tmin - 1.0f) m |= (1u << k);
        }
        return m;
#endif
    }

    void build(const std::vector<AABBf>& boxes) {
        nodes.clear(); leaves.clear();
        int n = (int)boxes.size();
        order.resize(n);
        for (int i = 0; i < n; ++i) order[i] = i;
        rootBox = AABBf::empty();
        rootRef = INT32_MIN;
        if (n == 0) return;
        nodes.reserve((size_t)n / 16 + 16);
        leaves.reserve((size_t)n / 8 + 16);
        std::vector<float> cx(n), cy(n), cz(n);
        for (int i = 0; i < n; ++i) {
            cx[i] = 0.5f * (boxes[i].minx + boxes[i].maxx);
            cy[i] = 0.5f * (boxes[i].miny + boxes[i].maxy);
            cz[i] = 0.5f * (boxes[i].minz + boxes[i].maxz);
        }
        rootRef = buildRec(0, n, boxes, cx, cy, cz, rootBox);
    }

    int32_t buildRec(int start, int end, const std::vector<AABBf>& boxes,
                     const std::vector<float>& cx, const std::vector<float>& cy, const std::vector<float>& cz,
                     AABBf& outBox) {
        AABBf box = AABBf::empty();
        for (int i = start; i < end; ++i) box.expand(boxes[order[i]]);
        outBox = box;
        int count = end - start;
        if (count <= 12) {
            int32_t lid = (int32_t)leaves.size();
            leaves.push_back({start, count, box});
            return ~lid;
        }
        auto splitRange = [&](int s, int e) -> int {
            AABBf cb = AABBf::empty();
            for (int i = s; i < e; ++i) cb.expand(cx[order[i]], cy[order[i]], cz[order[i]]);
            float dx = cb.maxx - cb.minx, dy = cb.maxy - cb.miny, dz = cb.maxz - cb.minz;
            int ax = (dx >= dy && dx >= dz) ? 0 : (dy >= dz ? 1 : 2);
            int m = s + (e - s) / 2;
            if (ax == 0) std::nth_element(order.begin()+s, order.begin()+m, order.begin()+e, [&](int32_t a, int32_t b){ return cx[a] < cx[b]; });
            else if (ax == 1) std::nth_element(order.begin()+s, order.begin()+m, order.begin()+e, [&](int32_t a, int32_t b){ return cy[a] < cy[b]; });
            else std::nth_element(order.begin()+s, order.begin()+m, order.begin()+e, [&](int32_t a, int32_t b){ return cz[a] < cz[b]; });
            return m;
        };
        int mid = splitRange(start, end);
        int spans[5]; int nSpans = 0;
        if (mid - start > 12) { int mL = splitRange(start, mid); spans[nSpans++] = start; spans[nSpans++] = mL; }
        else spans[nSpans++] = start;
        if (end - mid > 12) { int mR = splitRange(mid, end); spans[nSpans++] = mid; spans[nSpans++] = mR; }
        else spans[nSpans++] = mid;
        spans[nSpans] = end;

        int32_t nid = (int32_t)nodes.size();
        Node4 nd;
        for (int k = 0; k < 4; ++k) {
            nd.minx[k] = nd.miny[k] = nd.minz[k] = 1e30f;
            nd.maxx[k] = nd.maxy[k] = nd.maxz[k] = -1e30f;
            nd.child[k] = INT32_MIN;
        }
        nodes.push_back(nd);
        for (int k = 0; k < nSpans; ++k) {
            AABBf cb;
            int32_t cref = buildRec(spans[k], spans[k + 1], boxes, cx, cy, cz, cb);
            nodes[nid].minx[k] = cb.minx; nodes[nid].miny[k] = cb.miny; nodes[nid].minz[k] = cb.minz;
            nodes[nid].maxx[k] = cb.maxx; nodes[nid].maxy[k] = cb.maxy; nodes[nid].maxz[k] = cb.maxz;
            nodes[nid].child[k] = cref;
        }
        return nid;
    }

    void queryBox(const AABBf& q, std::vector<int32_t>& outTris) const {
        if (rootRef == INT32_MIN || !rootBox.overlaps(q)) return;
        int32_t st[128]; int sp = 0;
        st[sp++] = rootRef;
        while (sp > 0) {
            int32_t ref = st[--sp];
            if (ref < 0) {
                const Leaf& lf = leaves[~ref];
                for (int i = lf.start; i < lf.start + lf.count; ++i) outTris.push_back(order[i]);
            } else {
                const Node4& nd = nodes[ref];
                uint32_t m = overlapMask4(nd, q);
                for (int k = 0; k < 4; ++k) {
                    if ((m & (1u << k)) && nd.child[k] != INT32_MIN) st[sp++] = nd.child[k];
                }
            }
        }
    }
};

struct SmallPoly {
    int32_t planeId, canonId;
    int8_t canonSign;
    int32_t count;
    AABBf box;
    int32_t sVerts[16];
    int32_t sEdges[16];
    std::vector<int32_t> hVerts;
    std::vector<int32_t> hEdges;

    inline void clear() { count = 0; hVerts.clear(); hEdges.clear(); }
    inline int32_t vidx(int i) const { return (count <= 16 && hVerts.empty()) ? sVerts[i] : hVerts[i]; }
    inline int32_t edge(int i) const { return (count <= 16 && hEdges.empty()) ? sEdges[i] : hEdges[i]; }
    inline void push(int32_t vi, int32_t ep) {
        if (hVerts.empty()) {
            if (count < 16) { sVerts[count] = vi; sEdges[count] = ep; count++; return; }
            hVerts.assign(sVerts, sVerts + 16);
            hEdges.assign(sEdges, sEdges + 16);
        }
        hVerts.push_back(vi); hEdges.push_back(ep); count++;
    }
    inline void recomputeBox(const std::vector<HPoint256>& vpool) {
        box = AABBf::empty();
        for (int i = 0; i < count; ++i) {
            const auto& v = vpool[vidx(i)];
            box.expand((float)v.fx, (float)v.fy, (float)v.fz);
        }
    }
};

static inline int splitSmallPolyInPlace(SmallPoly& poly, int32_t splitPlaneId,
                                        const std::vector<Plane26>& planes,
                                        std::vector<HPoint256>& vpool,
                                        SmallPoly& backOut) {
    const Plane26& sp = planes[splitPlaneId];
    int n = poly.count;
    int stackS[64]; std::vector<int> heapS; int* signs = stackS;
    if (n > 64) { heapS.resize(n); signs = heapS.data(); }
    bool anyPos = false, anyNeg = false;
    for (int i = 0; i < n; ++i) {
        int s = classifyHPoint(vpool[poly.vidx(i)], sp);
        signs[i] = s;
        if (s > 0) anyPos = true;
        else if (s < 0) anyNeg = true;
    }
    if (!anyNeg || !anyPos) return 0;

    SmallPoly front;
    front.planeId = poly.planeId; front.canonId = poly.canonId; front.canonSign = poly.canonSign; front.clear();
    backOut.planeId = poly.planeId; backOut.canonId = poly.canonId; backOut.canonSign = poly.canonSign; backOut.clear();
    const Plane26& baseP = planes[poly.planeId];
    for (int i = 0; i < n; ++i) {
        int j = (i + 1 == n) ? 0 : i + 1;
        int si = signs[i], sj = signs[j];
        int32_t vi = poly.vidx(i);
        int32_t ep = poly.edge(i);
        if (si > 0) {
            front.push(vi, ep);
            if (sj < 0) {
                HPoint256 inter = intersectPlanes(baseP, planes[ep], sp);
                if (inter.valid) {
                    int32_t nid = (int32_t)vpool.size();
                    vpool.push_back(inter);
                    front.push(nid, splitPlaneId);
                    backOut.push(nid, ep);
                }
            }
        } else if (si < 0) {
            backOut.push(vi, ep);
            if (sj > 0) {
                HPoint256 inter = intersectPlanes(baseP, planes[ep], sp);
                if (inter.valid) {
                    int32_t nid = (int32_t)vpool.size();
                    vpool.push_back(inter);
                    backOut.push(nid, splitPlaneId);
                    front.push(nid, ep);
                }
            }
        } else {
            front.push(vi, sj < 0 ? splitPlaneId : ep);
            backOut.push(vi, sj > 0 ? splitPlaneId : ep);
        }
    }
    bool hf = front.count >= 3;
    bool hb = backOut.count >= 3;
    if (hf && hb) {
        front.recomputeBox(vpool);
        backOut.recomputeBox(vpool);
        poly = std::move(front);
        return 2;
    }
    if (hf) { front.recomputeBox(vpool); poly = std::move(front); return 0; }
    if (hb) { backOut.recomputeBox(vpool); poly = std::move(backOut); return 0; }
    return -1;
}

struct PlaneKey {
    int64_t nx, ny, nz;
    __int128 d;
    bool operator==(const PlaneKey& o) const {
        return nx == o.nx && ny == o.ny && nz == o.nz && d == o.d;
    }
};

struct PlaneKeyHash {
    size_t operator()(const PlaneKey& k) const {
        uint64_t h = (uint64_t)k.nx * 0x9e3779b97f4a7c15ULL;
        h ^= (uint64_t)k.ny * 0xbf58476d1ce4e5b9ULL;
        h ^= (uint64_t)k.nz * 0x94d049bb133111ebULL;
        h ^= (uint64_t)k.d * 0x517cc1b727220a95ULL;
        h ^= (uint64_t)((unsigned __int128)k.d >> 64) * 0x2545f4914f6cdd1dULL;
        return (size_t)(h ^ (h >> 33));
    }
};

static inline int64_t gcd64(int64_t a, int64_t b) {
    uint64_t ua = a < 0 ? (uint64_t)(-(a + 1)) + 1 : (uint64_t)a;
    uint64_t ub = b < 0 ? (uint64_t)(-(b + 1)) + 1 : (uint64_t)b;
    while (ub) { uint64_t t = ua % ub; ua = ub; ub = t; }
    return (int64_t)ua;
}

static inline PlaneKey canonicalizePlane(const Plane26& p, int& signOut) {
    int64_t g = gcd64(gcd64(p.nx, p.ny), p.nz);
    if (g <= 0) { signOut = 0; return {0, 0, 0, 0}; }
    int64_t nx = p.nx / g, ny = p.ny / g, nz = p.nz / g;
    __int128 d = p.d / g;
    signOut = 1;
    if (nx < 0 || (nx == 0 && ny < 0) || (nx == 0 && ny == 0 && nz < 0)) {
        nx = -nx; ny = -ny; nz = -nz; d = -d;
        signOut = -1;
    }
    return {nx, ny, nz, d};
}

static inline Plane26 makeEdgePlane(IPos26 a, IPos26 b, const Plane26& triPlane) {
    double ax = std::fabs(triPlane.fnx), ay = std::fabs(triPlane.fny), az = std::fabs(triPlane.fnz);
    IPos26 c = a;
    if (ax >= ay && ax >= az) c.x += (triPlane.nx > 0 ? 1 : -1);
    else if (ay >= az) c.y += (triPlane.ny > 0 ? 1 : -1);
    else c.z += (triPlane.nz > 0 ? 1 : -1);
    return Plane26::fromTri(a, b, c);
}

static inline bool pointInTri2D(double px, double py, double ax, double ay, double bx, double by, double cx, double cy) {
    double e0 = (bx - ax) * (py - ay) - (by - ay) * (px - ax);
    double e1 = (cx - bx) * (py - by) - (cy - by) * (px - bx);
    double e2 = (ax - cx) * (py - cy) - (ay - cy) * (px - cx);
    bool hasNeg = (e0 < -1e-9) || (e1 < -1e-9) || (e2 < -1e-9);
    bool hasPos = (e0 > 1e-9) || (e1 > 1e-9) || (e2 > 1e-9);
    return !(hasNeg && hasPos);
}

static inline double triSolidAngleQ(double qx, double qy, double qz,
                                    double ax, double ay, double az,
                                    double bx, double by, double bz,
                                    double cx, double cy, double cz) {
    ax -= qx; ay -= qy; az -= qz;
    bx -= qx; by -= qy; bz -= qz;
    cx -= qx; cy -= qy; cz -= qz;
    double la = std::sqrt(ax*ax + ay*ay + az*az);
    double lb = std::sqrt(bx*bx + by*by + bz*bz);
    double lc = std::sqrt(cx*cx + cy*cy + cz*cz);
    if (la < 1e-12 || lb < 1e-12 || lc < 1e-12) return 0.0;
    double num = ax * (by * cz - bz * cy) + ay * (bz * cx - bx * cz) + az * (bx * cy - by * cx);
    double den = la * lb * lc
               + (ax * bx + ay * by + az * bz) * lc
               + (bx * cx + by * cy + bz * cz) * la
               + (cx * ax + cy * ay + cz * az) * lb;
    return 2.0 * std::atan2(num, den);
}

static inline int rayTriSignedHitQ(double ox, double oy, double oz, double dx, double dy, double dz,
                                   double v0x, double v0y, double v0z,
                                   double v1x, double v1y, double v1z,
                                   double v2x, double v2y, double v2z, bool& amb) {
    double e1x = v1x - v0x, e1y = v1y - v0y, e1z = v1z - v0z;
    double e2x = v2x - v0x, e2y = v2y - v0y, e2z = v2z - v0z;
    double hx = dy * e2z - dz * e2y;
    double hy = dz * e2x - dx * e2z;
    double hz = dx * e2y - dy * e2x;
    double det = e1x * hx + e1y * hy + e1z * hz;
    if (std::fabs(det) < 1e-10) return 0;
    double f = 1.0 / det;
    double sx = ox - v0x, sy = oy - v0y, sz = oz - v0z;
    double u = f * (sx * hx + sy * hy + sz * hz);
    if (u < -1e-9 || u > 1.0 + 1e-9) return 0;
    double qx = sy * e1z - sz * e1y;
    double qy = sz * e1x - sx * e1z;
    double qz = sx * e1y - sy * e1x;
    double v = f * (dx * qx + dy * qy + dz * qz);
    if (v < -1e-9 || u + v > 1.0 + 1e-9) return 0;
    double t = f * (e2x * qx + e2y * qy + e2z * qz);
    if (t <= 1e-7) return 0;
    if (u < 1e-7 || v < 1e-7 || u + v > 1.0 - 1e-7) amb = true;
    return (det < 0.0) ? 1 : -1;
}

struct OpenBoundaryCone {
    struct BEdge { double ux, uy, uz, vx, vy, vz; };
    std::vector<BEdge> edges;
    double ax = 0.0, ay = 0.0, az = 0.0;
    bool isOpen = false;

    void build(const std::vector<IPos26>& qv, const uint32_t* idx, int32_t nT) {
        edges.clear();
        isOpen = false;
        if (nT <= 0 || nT > 50000) return;
        qorcut_apex::FlatHash64 ec;
        ec.init((size_t)nT * 4 + 16);
        auto packPt = [](IPos26 p) -> uint64_t {
            uint64_t h = qorcut_apex::apexMix64((uint32_t)(p.x + 33554432));
            h ^= qorcut_apex::apexMix64((uint64_t)(uint32_t)(p.y + 33554432) + 0x9e3779b97f4a7c15ULL);
            h ^= qorcut_apex::apexMix64((uint64_t)(uint32_t)(p.z + 33554432) + 0xbf58476d1ce4e5b9ULL);
            return h;
        };
        auto eKey = [&](IPos26 a, IPos26 b) -> uint64_t {
            return packPt(a) * 0x9e3779b97f4a7c15ULL ^ (packPt(b) + 0xbf58476d1ce4e5b9ULL);
        };
        double meshArea = 0.0;
        for (int32_t t = 0; t < nT; ++t) {
            IPos26 v0 = qv[idx[3*t]], v1 = qv[idx[3*t+1]], v2 = qv[idx[3*t+2]];
            double ex1 = (double)v1.x - v0.x, ey1 = (double)v1.y - v0.y, ez1 = (double)v1.z - v0.z;
            double ex2 = (double)v2.x - v0.x, ey2 = (double)v2.y - v0.y, ez2 = (double)v2.z - v0.z;
            double nx = ey1 * ez2 - ez1 * ey2, ny = ez1 * ex2 - ex1 * ez2, nz = ex1 * ey2 - ey1 * ex2;
            meshArea += 0.5 * std::sqrt(nx * nx + ny * ny + nz * nz);
            ec.upsert(eKey(v0, v1), 0) += 1;
            ec.upsert(eKey(v1, v2), 0) += 1;
            ec.upsert(eKey(v2, v0), 0) += 1;
        }
        double sx = 0, sy = 0, sz = 0;
        for (int32_t t = 0; t < nT; ++t) {
            IPos26 vs[3] = {qv[idx[3*t]], qv[idx[3*t+1]], qv[idx[3*t+2]]};
            for (int e = 0; e < 3; ++e) {
                IPos26 u = vs[e], v = vs[(e + 1) % 3];
                int32_t* fp = ec.find(eKey(u, v));
                int32_t* rp = ec.find(eKey(v, u));
                if ((fp ? *fp : 0) > (rp ? *rp : 0)) {
                    edges.push_back({(double)u.x, (double)u.y, (double)u.z, (double)v.x, (double)v.y, (double)v.z});
                    sx += (double)u.x + (double)v.x;
                    sy += (double)u.y + (double)v.y;
                    sz += (double)u.z + (double)v.z;
                }
            }
        }
        if (!edges.empty()) {
            double inv = 0.5 / (double)edges.size();
            ax = sx * inv; ay = sy * inv; az = sz * inv;
            double anx = 0.0, any = 0.0, anz = 0.0;
            double perim = 0.0;
            for (const auto& ed : edges) {
                double ux = ed.ux - ax, uy = ed.uy - ay, uz = ed.uz - az;
                double vx = ed.vx - ax, vy = ed.vy - ay, vz = ed.vz - az;
                anx += uy * vz - uz * vy;
                any += uz * vx - ux * vz;
                anz += ux * vy - uy * vx;
                double dx = ed.vx - ed.ux, dy = ed.vy - ed.uy, dz = ed.vz - ed.uz;
                perim += std::sqrt(dx * dx + dy * dy + dz * dz);
            }
            double holeArea = 0.5 * std::sqrt(anx * anx + any * any + anz * anz);
            if (holeArea > meshArea * 5e-3 && holeArea > perim * perim * 1e-4) {
                isOpen = true;
            } else {
                edges.clear();
            }
        }
    }
};

static bool isPointInsideBVH4(
    double px, double py, double pz,
    const std::vector<IPos26>& qverts, const uint32_t* tris,
    const std::vector<AABBf>& tboxes, const BVH4& bvh, const OpenBoundaryCone& cone
) {
    if (bvh.rootRef == INT32_MIN) return false;
    if (!cone.isOpen) {
        if (px < bvh.rootBox.minx || px > bvh.rootBox.maxx ||
            py < bvh.rootBox.miny || py > bvh.rootBox.maxy ||
            pz < bvh.rootBox.minz || pz > bvh.rootBox.maxz) return false;
    }
    static const double dirs[3][3] = {
        {1.0, 0.00013719, 0.00021931},
        {0.00017311, 1.0, 0.00011293},
        {0.00023117, 0.00015109, 1.0}
    };
    double wClose = 0.0;
    if (cone.isOpen) {
        constexpr double INV4PI = 1.0 / (4.0 * 3.14159265358979323846);
        double om = 0.0;
        for (const auto& e : cone.edges) {
            om += triSolidAngleQ(px, py, pz, e.vx, e.vy, e.vz, e.ux, e.uy, e.uz, cone.ax, cone.ay, cone.az);
        }
        wClose = om * INV4PI;
    }
    int insideVotes = 0;
    for (int d = 0; d < 3; ++d) {
        double dx = dirs[d][0], dy = dirs[d][1], dz = dirs[d][2];
        float fpx = (float)px, fpy = (float)py, fpz = (float)pz;
        float fix = (float)(1.0 / dx), fiy = (float)(1.0 / dy), fiz = (float)(1.0 / dz);
        int signedHits = 0, crossings = 0;
        bool ambiguous = false;
        int32_t st[128]; int sp = 0;
        st[sp++] = bvh.rootRef;
        while (sp > 0) {
            int32_t ref = st[--sp];
            if (ref < 0) {
                const auto& lf = bvh.leaves[~ref];
                for (int i = lf.start; i < lf.start + lf.count; ++i) {
                    int32_t t = bvh.order[i];
                    const AABBf& tb = tboxes[t];
                    float a1 = (tb.minx - fpx) * fix, a2 = (tb.maxx - fpx) * fix;
                    float lmin = std::min(a1, a2), lmax = std::max(a1, a2);
                    float b1 = (tb.miny - fpy) * fiy, b2 = (tb.maxy - fpy) * fiy;
                    lmin = std::max(lmin, std::min(b1, b2)); lmax = std::min(lmax, std::max(b1, b2));
                    float c1 = (tb.minz - fpz) * fiz, c2 = (tb.maxz - fpz) * fiz;
                    lmin = std::max(lmin, std::min(c1, c2)); lmax = std::min(lmax, std::max(c1, c2));
                    if (lmax < -1.0f || lmax < lmin - 1.0f) continue;
                    IPos26 v0 = qverts[tris[3 * t]];
                    IPos26 v1 = qverts[tris[3 * t + 1]];
                    IPos26 v2 = qverts[tris[3 * t + 2]];
                    int sh = rayTriSignedHitQ(px, py, pz, dx, dy, dz,
                        (double)v0.x, (double)v0.y, (double)v0.z,
                        (double)v1.x, (double)v1.y, (double)v1.z,
                        (double)v2.x, (double)v2.y, (double)v2.z, ambiguous);
                    if (sh != 0) { signedHits += sh; crossings++; }
                }
            } else {
                const auto& nd = bvh.nodes[ref];
                uint32_t m = BVH4::rayMask4(nd, fpx, fpy, fpz, fix, fiy, fiz);
                for (int k = 0; k < 4; ++k) {
                    if ((m & (1u << k)) && nd.child[k] != INT32_MIN) st[sp++] = nd.child[k];
                }
            }
        }
        if (cone.isOpen) {
            for (const auto& e : cone.edges) {
                signedHits += rayTriSignedHitQ(px, py, pz, dx, dy, dz,
                    e.vx, e.vy, e.vz, e.ux, e.uy, e.uz, cone.ax, cone.ay, cone.az, ambiguous);
            }
            double wn = (double)signedHits - wClose;
            if (!ambiguous) return wn > 0.5;
            if (wn > 0.5) insideVotes++;
        } else {
            if (!ambiguous) return (crossings & 1) != 0;
            if (crossings & 1) insideVotes++;
        }
    }
    return insideVotes >= 2;
}

static inline int triPlaneRelation(const Plane26& p, IPos26 a, IPos26 b, IPos26 c) {
    int s0 = p.classifyPos(a);
    int s1 = p.classifyPos(b);
    int s2 = p.classifyPos(c);
    if (s0 == 0 && s1 == 0 && s2 == 0) return 2;
    if ((s0 > 0 || s1 > 0 || s2 > 0) && (s0 < 0 || s1 < 0 || s2 < 0)) return 1;
    return 0;
}

static inline bool triTriIntervalOverlap(const Plane26& pA, IPos26 a0, IPos26 a1, IPos26 a2,
                                         const Plane26& pB, IPos26 b0, IPos26 b1, IPos26 b2) {
    double dx = pA.fny * pB.fnz - pA.fnz * pB.fny;
    double dy = pA.fnz * pB.fnx - pA.fnx * pB.fnz;
    double dz = pA.fnx * pB.fny - pA.fny * pB.fnx;
    double ax = std::fabs(dx), ay = std::fabs(dy), az = std::fabs(dz);
    if (ax + ay + az < 1e-12) return true;
    auto proj = [&](IPos26 q) -> double {
        return (ax >= ay && ax >= az) ? (double)q.x : ((ay >= az) ? (double)q.y : (double)q.z);
    };
    auto evalInterval = [&](const Plane26& pl, IPos26 v0, IPos26 v1, IPos26 v2, double& tLo, double& tHi) -> bool {
        double d0 = pl.fnx * v0.x + pl.fny * v0.y + pl.fnz * v0.z + pl.fd;
        double d1 = pl.fnx * v1.x + pl.fny * v1.y + pl.fnz * v1.z + pl.fd;
        double d2 = pl.fnx * v2.x + pl.fny * v2.y + pl.fnz * v2.z + pl.fd;
        double p0 = proj(v0), p1 = proj(v1), p2 = proj(v2);
        double ds[3] = {d0, d1, d2}, ps[3] = {p0, p1, p2};
        tLo = 1e30; tHi = -1e30;
        for (int e = 0; e < 3; ++e) {
            int ne = (e + 1) % 3;
            double da = ds[e], db = ds[ne];
            if (da == 0.0) {
                if (ps[e] < tLo) tLo = ps[e];
                if (ps[e] > tHi) tHi = ps[e];
            } else if ((da > 0.0 && db < 0.0) || (da < 0.0 && db > 0.0)) {
                double t = ps[e] + (ps[ne] - ps[e]) * (da / (da - db));
                if (t < tLo) tLo = t;
                if (t > tHi) tHi = t;
            }
        }
        return tLo <= tHi;
    };
    double aLo, aHi, bLo, bHi;
    if (!evalInterval(pB, a0, a1, a2, aLo, aHi)) return false;
    if (!evalInterval(pA, b0, b1, b2, bLo, bHi)) return false;
    double pad = std::max(1.0, (std::max(aHi, bHi) - std::min(aLo, bLo)) * 1e-4);
    return !(aHi < bLo - pad || bHi < aLo - pad);
}

static void stitchSeamTJunctions(qorcut_apex::ApexOutMesh& out, double halfExt) {
    size_t nT = out.idx.size() / 3;
    size_t nV = out.pos.size() / 3;
    if (nT < 4 || nV < 4 || nT > 60000) return;
    double invTol = 1e4 / std::max(halfExt, 1e-6);
    qorcut_apex::FlatHash64 vmap;
    vmap.init(nV * 2 + 16);
    std::vector<uint32_t> remap(nV);
    std::vector<uint32_t> repVert;
    repVert.reserve(nV);
    for (size_t i = 0; i < nV; ++i) {
        int64_t qx = (int64_t)std::llround((double)out.pos[3*i] * invTol);
        int64_t qy = (int64_t)std::llround((double)out.pos[3*i+1] * invTol);
        int64_t qz = (int64_t)std::llround((double)out.pos[3*i+2] * invTol);
        uint64_t k = qorcut_apex::apexMix64((uint64_t)qx) ^
                     qorcut_apex::apexMix64((uint64_t)qy + 0x9e3779b97f4a7c15ULL) ^
                     qorcut_apex::apexMix64((uint64_t)qz + 0xbf58476d1ce4e5b9ULL);
        int32_t* f = vmap.find(k);
        if (f) remap[i] = (uint32_t)*f;
        else {
            uint32_t id = (uint32_t)repVert.size();
            vmap.upsert(k, (int32_t)id) = (int32_t)id;
            remap[i] = id;
            repVert.push_back((uint32_t)i);
        }
    }
    qorcut_apex::FlatHash64 ec;
    ec.init(nT * 4 + 16);
    auto ek = [](uint32_t u, uint32_t v) -> uint64_t { return ((uint64_t)u << 32) | (uint64_t)v; };
    for (size_t t = 0; t < nT; ++t) {
        uint32_t r0 = remap[out.idx[3*t]], r1 = remap[out.idx[3*t+1]], r2 = remap[out.idx[3*t+2]];
        if (r0 == r1 || r1 == r2 || r2 == r0) continue;
        ec.upsert(ek(r0, r1), 0) += 1;
        ec.upsert(ek(r1, r2), 0) += 1;
        ec.upsert(ek(r2, r0), 0) += 1;
    }
    struct OpenRef { uint32_t tri; uint8_t e; uint32_t ru, rv; };
    std::vector<OpenRef> opens;
    std::vector<uint8_t> isBndV(repVert.size(), 0);
    std::vector<uint32_t> bndVerts;
    for (size_t t = 0; t < nT; ++t) {
        uint32_t r[3] = {remap[out.idx[3*t]], remap[out.idx[3*t+1]], remap[out.idx[3*t+2]]};
        if (r[0] == r[1] || r[1] == r[2] || r[2] == r[0]) continue;
        for (uint8_t e = 0; e < 3; ++e) {
            uint32_t u = r[e], v = r[(e + 1) % 3];
            int32_t* fp = ec.find(ek(u, v));
            int32_t* rp = ec.find(ek(v, u));
            if ((fp ? *fp : 0) != (rp ? *rp : 0)) {
                opens.push_back({(uint32_t)t, e, u, v});
                if (!isBndV[u]) { isBndV[u] = 1; bndVerts.push_back(u); }
                if (!isBndV[v]) { isBndV[v] = 1; bndVerts.push_back(v); }
            }
        }
    }
    if (opens.empty() || opens.size() > 1200 || bndVerts.size() > 1200) return;

    std::vector<float> bvx(bndVerts.size()), bvy(bndVerts.size()), bvz(bndVerts.size());
    for (size_t i = 0; i < bndVerts.size(); ++i) {
        uint32_t vi = repVert[bndVerts[i]];
        bvx[i] = out.pos[3*vi]; bvy[i] = out.pos[3*vi+1]; bvz[i] = out.pos[3*vi+2];
    }
    bool hasUV = !out.uv.empty();
    double epsDist = std::max(halfExt * 2e-4, 1e-6);
    double epsDistSq = epsDist * epsDist;
    std::vector<uint8_t> triDead(nT, 0);
    std::vector<uint32_t> addIdx;
    std::vector<uint16_t> addMat;

    for (const auto& op : opens) {
        if (triDead[op.tri]) continue;
        uint32_t i0 = out.idx[3*op.tri + op.e];
        uint32_t i1 = out.idx[3*op.tri + ((op.e + 1) % 3)];
        uint32_t i2 = out.idx[3*op.tri + ((op.e + 2) % 3)];
        double ax = out.pos[3*i0], ay = out.pos[3*i0+1], az = out.pos[3*i0+2];
        double bx = out.pos[3*i1], by = out.pos[3*i1+1], bz = out.pos[3*i1+2];
        double ex = bx - ax, ey = by - ay, ez = bz - az;
        double lenSq = ex*ex + ey*ey + ez*ez;
        if (lenSq < 1e-14) continue;
        double invLenSq = 1.0 / lenSq;
        float minx = (float)(std::min(ax, bx) - epsDist), maxx = (float)(std::max(ax, bx) + epsDist);
        float miny = (float)(std::min(ay, by) - epsDist), maxy = (float)(std::max(ay, by) + epsDist);
        float minz = (float)(std::min(az, bz) - epsDist), maxz = (float)(std::max(az, bz) + epsDist);

        std::vector<std::pair<double, uint32_t>> splits;
        for (size_t k = 0; k < bndVerts.size(); ++k) {
            uint32_t rv = bndVerts[k];
            if (rv == op.ru || rv == op.rv) continue;
            float px = bvx[k], py = bvy[k], pz = bvz[k];
            if (px < minx || px > maxx || py < miny || py > maxy || pz < minz || pz > maxz) continue;
            double dx = (double)px - ax, dy = (double)py - ay, dz = (double)pz - az;
            double t = (dx*ex + dy*ey + dz*ez) * invLenSq;
            if (t <= 1e-4 || t >= 1.0 - 1e-4) continue;
            double rx = dx - t*ex, ry = dy - t*ey, rz = dz - t*ez;
            if (rx*rx + ry*ry + rz*rz <= epsDistSq) {
                splits.push_back({t, repVert[rv]});
            }
        }
        if (splits.empty()) continue;
        std::sort(splits.begin(), splits.end(), [](const auto& a, const auto& b){ return a.first < b.first; });
        triDead[op.tri] = 1;
        uint16_t mat = out.mat[op.tri];
        uint32_t prevV = i0;
        for (const auto& sp : splits) {
            uint32_t midV = (uint32_t)(out.pos.size() / 3);
            out.pos.push_back(out.pos[3*sp.second]);
            out.pos.push_back(out.pos[3*sp.second+1]);
            out.pos.push_back(out.pos[3*sp.second+2]);
            if (hasUV) {
                float tf = (float)sp.first;
                out.uv.push_back(out.uv[2*i0] + (out.uv[2*i1] - out.uv[2*i0]) * tf);
                out.uv.push_back(out.uv[2*i0+1] + (out.uv[2*i1+1] - out.uv[2*i0+1]) * tf);
            }
            addIdx.push_back(prevV); addIdx.push_back(midV); addIdx.push_back(i2);
            addMat.push_back(mat);
            prevV = midV;
        }
        addIdx.push_back(prevV); addIdx.push_back(i1); addIdx.push_back(i2);
        addMat.push_back(mat);
    }

    if (!addIdx.empty()) {
        std::vector<uint32_t> newIdx;
        std::vector<uint16_t> newMat;
        newIdx.reserve(out.idx.size() + addIdx.size());
        newMat.reserve(out.mat.size() + addMat.size());
        for (size_t t = 0; t < nT; ++t) {
            if (!triDead[t]) {
                newIdx.push_back(out.idx[3*t]); newIdx.push_back(out.idx[3*t+1]); newIdx.push_back(out.idx[3*t+2]);
                newMat.push_back(out.mat[t]);
            }
        }
        newIdx.insert(newIdx.end(), addIdx.begin(), addIdx.end());
        newMat.insert(newMat.end(), addMat.begin(), addMat.end());
        out.idx.swap(newIdx);
        out.mat.swap(newMat);
    }
}

struct DSU {
    std::vector<int32_t> p;
    void init(int n) { p.resize(n); for (int i = 0; i < n; ++i) p[i] = i; }
    int32_t find(int32_t x) {
        while (p[x] != x) { p[x] = p[p[x]]; x = p[x]; }
        return x;
    }
    void unite(int32_t a, int32_t b) {
        a = find(a); b = find(b);
        if (a != b) p[a] = b;
    }
};

template <typename Real>
static void runPlaneBSP(
    const Real* posA, const float* uvA, const uint32_t* idxA, const uint16_t* matA, int32_t vA, int32_t tA,
    const Real* posB, const float* uvB, const uint32_t* idxB, const uint16_t* matB, int32_t vB, int32_t tB,
    int op, qorcut_apex::ApexOutMesh& out, int sideMask = 3
) {
    out.clear();
    if (vA < 3 || tA < 1 || vB < 3 || tB < 1) return;

    double gminx = 1e30, gminy = 1e30, gminz = 1e30, gmaxx = -1e30, gmaxy = -1e30, gmaxz = -1e30;
    for (int32_t i = 0; i < vA; ++i) {
        double x = (double)posA[3*i], y = (double)posA[3*i+1], z = (double)posA[3*i+2];
        if (x < gminx) gminx = x;
        if (y < gminy) gminy = y;
        if (z < gminz) gminz = z;
        if (x > gmaxx) gmaxx = x;
        if (y > gmaxy) gmaxy = y;
        if (z > gmaxz) gmaxz = z;
    }
    for (int32_t i = 0; i < vB; ++i) {
        double x = (double)posB[3*i], y = (double)posB[3*i+1], z = (double)posB[3*i+2];
        if (x < gminx) gminx = x;
        if (y < gminy) gminy = y;
        if (z < gminz) gminz = z;
        if (x > gmaxx) gmaxx = x;
        if (y > gmaxy) gmaxy = y;
        if (z > gmaxz) gmaxz = z;
    }
    double cx = 0.5 * (gminx + gmaxx);
    double cy = 0.5 * (gminy + gmaxy);
    double cz = 0.5 * (gminz + gmaxz);
    double halfExt = std::max({gmaxx - gminx, gmaxy - gminy, gmaxz - gminz, 1e-9}) * 0.5;
    constexpr double QMAX = (sizeof(Real) == 4) ? 2097152.0 : 16777216.0;
    double scale = QMAX / halfExt;
    double invScale = halfExt / QMAX;

    std::vector<IPos26> qA((size_t)vA), qB((size_t)vB);
    for (int32_t i = 0; i < vA; ++i) {
        qA[i] = {
            (int32_t)std::llround(((double)posA[3*i]     - cx) * scale),
            (int32_t)std::llround(((double)posA[3*i + 1] - cy) * scale),
            (int32_t)std::llround(((double)posA[3*i + 2] - cz) * scale)
        };
    }
    for (int32_t i = 0; i < vB; ++i) {
        qB[i] = {
            (int32_t)std::llround(((double)posB[3*i]     - cx) * scale),
            (int32_t)std::llround(((double)posB[3*i + 1] - cy) * scale),
            (int32_t)std::llround(((double)posB[3*i + 2] - cz) * scale)
        };
    }

    std::vector<AABBf> boxA((size_t)tA), boxB((size_t)tB);
    AABBf fullA = AABBf::empty(), fullB = AABBf::empty();
    for (int32_t t = 0; t < tA; ++t) {
        IPos26 a = qA[idxA[3*t]], b = qA[idxA[3*t+1]], c = qA[idxA[3*t+2]];
        AABBf bx = {
            (float)std::min({a.x, b.x, c.x}), (float)std::min({a.y, b.y, c.y}), (float)std::min({a.z, b.z, c.z}),
            (float)std::max({a.x, b.x, c.x}), (float)std::max({a.y, b.y, c.y}), (float)std::max({a.z, b.z, c.z})
        };
        boxA[t] = bx; fullA.expand(bx);
    }
    for (int32_t t = 0; t < tB; ++t) {
        IPos26 a = qB[idxB[3*t]], b = qB[idxB[3*t+1]], c = qB[idxB[3*t+2]];
        AABBf bx = {
            (float)std::min({a.x, b.x, c.x}), (float)std::min({a.y, b.y, c.y}), (float)std::min({a.z, b.z, c.z}),
            (float)std::max({a.x, b.x, c.x}), (float)std::max({a.y, b.y, c.y}), (float)std::max({a.z, b.z, c.z})
        };
        boxB[t] = bx; fullB.expand(bx);
    }

    AABBf ovBox = AABBf::intersect(fullA, fullB);
    BVH4 bvhA, bvhB;
    OpenBoundaryCone coneA, coneB;
    std::vector<uint32_t> flipIdxA, flipIdxB;
    if ((sideMask & 2) || !ovBox.valid()) { bvhA.build(boxA); coneA.build(qA, idxA, tA); }
    if ((sideMask & 1) || !ovBox.valid()) { bvhB.build(boxB); coneB.build(qB, idxB, tB); }
    auto checkAndFixWinding = [&](const std::vector<IPos26>& qv, const uint32_t*& idxPtr, int32_t nT,
                                  const OpenBoundaryCone& cone, std::vector<uint32_t>& storage) {
        if (cone.isOpen || nT < 4) return;
        double sv = 0.0;
        for (int32_t t = 0; t < nT; ++t) {
            IPos26 a = qv[idxPtr[3*t]], b = qv[idxPtr[3*t+1]], c = qv[idxPtr[3*t+2]];
            sv += (double)a.x * ((double)b.y * c.z - (double)b.z * c.y)
                + (double)a.y * ((double)b.z * c.x - (double)b.x * c.z)
                + (double)a.z * ((double)b.x * c.y - (double)b.y * c.x);
        }
        if (sv < -1.0) {
            storage.resize((size_t)nT * 3);
            for (int32_t t = 0; t < nT; ++t) {
                storage[3*t]     = idxPtr[3*t];
                storage[3*t + 1] = idxPtr[3*t + 2];
                storage[3*t + 2] = idxPtr[3*t + 1];
            }
            idxPtr = storage.data();
        }
    };
    checkAndFixWinding(qA, idxA, tA, coneA, flipIdxA);
    checkAndFixWinding(qB, idxB, tB, coneB, flipIdxB);
    if (sideMask == 1) { bvhA.rootBox = fullA; }
    if (sideMask == 2) { bvhB.rootBox = fullB; }

    std::vector<Plane26> planes;
    planes.reserve(4096);
    std::vector<int32_t> triPlaneA((size_t)tA, -1), triPlaneB((size_t)tB, -1);
    std::vector<int32_t> triCanonA((size_t)tA, -1), triCanonB((size_t)tB, -1);
    std::vector<int8_t>  triCsignA((size_t)tA, 0),  triCsignB((size_t)tB, 0);
    std::unordered_map<PlaneKey, int32_t, PlaneKeyHash> canonMap;
    canonMap.reserve(2048);

    auto ensurePlane = [&](const std::vector<IPos26>& qv, const uint32_t* tris, int32_t t,
                           std::vector<int32_t>& tp, std::vector<int32_t>& tc, std::vector<int8_t>& tcs) -> int32_t {
        if (tp[t] != -1) return tp[t];
        Plane26 p = Plane26::fromTri(qv[tris[3*t]], qv[tris[3*t+1]], qv[tris[3*t+2]]);
        int32_t pid = (int32_t)planes.size();
        planes.push_back(p);
        tp[t] = pid;
        int sgn = 0;
        PlaneKey key = canonicalizePlane(p, sgn);
        auto it = canonMap.find(key);
        if (it == canonMap.end()) {
            int32_t cid = (int32_t)canonMap.size();
            canonMap.emplace(key, cid);
            tc[t] = cid;
        } else {
            tc[t] = it->second;
        }
        tcs[t] = (int8_t)sgn;
        return pid;
    };

    std::vector<uint8_t> dirtyA((size_t)tA, 0), dirtyB((size_t)tB, 0);
    std::vector<std::vector<int32_t>> adjA((size_t)tA), adjB((size_t)tB);
    if (ovBox.valid()) {
        std::vector<int32_t> hits; hits.reserve(64);
        if (sideMask & 1) {
            for (int32_t ta = 0; ta < tA; ++ta) {
                if (!boxA[ta].overlaps(ovBox)) continue;
                hits.clear();
                bvhB.queryBox(boxA[ta], hits);
                for (int32_t tb : hits) {
                    if (!boxA[ta].overlaps(boxB[tb])) continue;
                    int32_t pa = ensurePlane(qA, idxA, ta, triPlaneA, triCanonA, triCsignA);
                    if (planes[pa].nx == 0 && planes[pa].ny == 0 && planes[pa].nz == 0) continue;
                    IPos26 b0 = qB[idxB[3*tb]], b1 = qB[idxB[3*tb+1]], b2 = qB[idxB[3*tb+2]];
                    int relB = triPlaneRelation(planes[pa], b0, b1, b2);
                    if (relB == 0) continue;
                    int32_t pb = ensurePlane(qB, idxB, tb, triPlaneB, triCanonB, triCsignB);
                    if (planes[pb].nx == 0 && planes[pb].ny == 0 && planes[pb].nz == 0) continue;
                    IPos26 a0 = qA[idxA[3*ta]], a1 = qA[idxA[3*ta+1]], a2 = qA[idxA[3*ta+2]];
                    int relA = triPlaneRelation(planes[pb], a0, a1, a2);
                    if (relA == 0) continue;
                    if (relA == 1 && relB == 1 && !triTriIntervalOverlap(planes[pa], a0, a1, a2, planes[pb], b0, b1, b2)) continue;
                    dirtyA[ta] = 1; dirtyB[tb] = 1;
                    adjA[ta].push_back(tb);
                    if (sideMask & 2) adjB[tb].push_back(ta);
                }
            }
        } else if (sideMask & 2) {
            for (int32_t tb = 0; tb < tB; ++tb) {
                if (!boxB[tb].overlaps(ovBox)) continue;
                hits.clear();
                bvhA.queryBox(boxB[tb], hits);
                for (int32_t ta : hits) {
                    if (!boxA[ta].overlaps(boxB[tb])) continue;
                    int32_t pa = ensurePlane(qA, idxA, ta, triPlaneA, triCanonA, triCsignA);
                    if (planes[pa].nx == 0 && planes[pa].ny == 0 && planes[pa].nz == 0) continue;
                    IPos26 b0 = qB[idxB[3*tb]], b1 = qB[idxB[3*tb+1]], b2 = qB[idxB[3*tb+2]];
                    int relB = triPlaneRelation(planes[pa], b0, b1, b2);
                    if (relB == 0) continue;
                    int32_t pb = ensurePlane(qB, idxB, tb, triPlaneB, triCanonB, triCsignB);
                    if (planes[pb].nx == 0 && planes[pb].ny == 0 && planes[pb].nz == 0) continue;
                    IPos26 a0 = qA[idxA[3*ta]], a1 = qA[idxA[3*ta+1]], a2 = qA[idxA[3*ta+2]];
                    int relA = triPlaneRelation(planes[pb], a0, a1, a2);
                    if (relA == 0) continue;
                    if (relA == 1 && relB == 1 && !triTriIntervalOverlap(planes[pa], a0, a1, a2, planes[pb], b0, b1, b2)) continue;
                    dirtyA[ta] = 1; dirtyB[tb] = 1;
                    adjB[tb].push_back(ta);
                }
            }
        }
    }

    struct EdgeInfo { IPos26 a, b; int32_t edgePlaneId; AABBf box; };
    std::unordered_map<int32_t, std::vector<EdgeInfo>> coplanarBoundaryA, coplanarBoundaryB;

    auto buildCoplanarBoundaries = [&](
        const std::vector<uint8_t>& dirty, const uint32_t* tris, const std::vector<IPos26>& qv,
        const std::vector<int32_t>& tPlane, const std::vector<int32_t>& tCanon,
        std::unordered_map<int32_t, std::vector<EdgeInfo>>& outMap
    ) {
        std::unordered_map<int32_t, std::vector<int32_t>> groups;
        for (int32_t t = 0; t < (int32_t)dirty.size(); ++t) {
            if (dirty[t] && tCanon[t] >= 0) groups[tCanon[t]].push_back(t);
        }
        auto packPt = [](IPos26 p) -> uint64_t {
            return ((uint64_t)(uint32_t)(p.x + 33554432) << 42) ^
                   ((uint64_t)(uint32_t)(p.y + 33554432) << 21) ^
                   (uint64_t)(uint32_t)(p.z + 33554432);
        };
        for (auto& kv : groups) {
            int32_t cid = kv.first;
            const auto& tlist = kv.second;
            std::unordered_map<uint64_t, int> edgeCount;
            edgeCount.reserve(tlist.size() * 3);
            struct RawE { IPos26 a, b; int32_t tp; uint64_t fwd, rev; };
            std::vector<RawE> raws;
            raws.reserve(tlist.size() * 3);
            for (int32_t t : tlist) {
                IPos26 v[3] = {qv[tris[3*t]], qv[tris[3*t+1]], qv[tris[3*t+2]]};
                for (int e = 0; e < 3; ++e) {
                    IPos26 a = v[e], b = v[(e + 1) % 3];
                    uint64_t ha = packPt(a), hb = packPt(b);
                    uint64_t fwd = ha * 0x9e3779b97f4a7c15ULL ^ (hb + 0xbf58476d1ce4e5b9ULL);
                    uint64_t rev = hb * 0x9e3779b97f4a7c15ULL ^ (ha + 0xbf58476d1ce4e5b9ULL);
                    edgeCount[fwd]++;
                    raws.push_back({a, b, tPlane[t], fwd, rev});
                }
            }
            auto& bnd = outMap[cid];
            for (const auto& re : raws) {
                auto itRev = edgeCount.find(re.rev);
                if (itRev != edgeCount.end() && itRev->second > 0) continue;
                Plane26 tpCopy = planes[re.tp];
                int32_t epid = (int32_t)planes.size();
                planes.push_back(makeEdgePlane(re.a, re.b, tpCopy));
                AABBf eb = AABBf::empty();
                eb.expand((float)re.a.x, (float)re.a.y, (float)re.a.z);
                eb.expand((float)re.b.x, (float)re.b.y, (float)re.b.z);
                bnd.push_back({re.a, re.b, epid, eb});
            }
        }
    };

    if (sideMask & 2) buildCoplanarBoundaries(dirtyA, idxA, qA, triPlaneA, triCanonA, coplanarBoundaryA);
    if (sideMask & 1) buildCoplanarBoundaries(dirtyB, idxB, qB, triPlaneB, triCanonB, coplanarBoundaryB);

    bool hasUV = (uvA != nullptr) || (uvB != nullptr);
    out.pos.reserve((size_t)(vA + vB) * 3);
    if (hasUV) out.uv.reserve((size_t)(vA + vB) * 2);
    out.idx.reserve((size_t)(tA + tB) * 3);
    out.mat.reserve((size_t)(tA + tB));

    double minAreaSq = (halfExt * halfExt) * 1e-16;
    auto emitTriW = [&](float ax, float ay, float az, float au, float av,
                        float bx, float by, float bz, float bu, float bv,
                        float cx2, float cy2, float cz2, float cu, float cv,
                        uint16_t matId, bool flip) {
        double ux = (double)bx - ax, uy = (double)by - ay, uz = (double)bz - az;
        double vx = (double)cx2 - ax, vy = (double)cy2 - ay, vz = (double)cz2 - az;
        double nx = uy * vz - uz * vy, ny = uz * vx - ux * vz, nz = ux * vy - uy * vx;
        if (nx * nx + ny * ny + nz * nz <= minAreaSq) return;
        uint32_t base = (uint32_t)(out.pos.size() / 3);
        out.pos.push_back(ax); out.pos.push_back(ay); out.pos.push_back(az);
        if (flip) {
            out.pos.push_back(cx2); out.pos.push_back(cy2); out.pos.push_back(cz2);
            out.pos.push_back(bx); out.pos.push_back(by); out.pos.push_back(bz);
        } else {
            out.pos.push_back(bx); out.pos.push_back(by); out.pos.push_back(bz);
            out.pos.push_back(cx2); out.pos.push_back(cy2); out.pos.push_back(cz2);
        }
        if (hasUV) {
            out.uv.push_back(au); out.uv.push_back(av);
            if (flip) { out.uv.push_back(cu); out.uv.push_back(cv); out.uv.push_back(bu); out.uv.push_back(bv); }
            else      { out.uv.push_back(bu); out.uv.push_back(bv); out.uv.push_back(cu); out.uv.push_back(cv); }
        }
        out.idx.push_back(base); out.idx.push_back(base + 1); out.idx.push_back(base + 2);
        out.mat.push_back(matId);
    };

    auto processDirty = [&](
        bool isMeshA,
        const std::vector<IPos26>& qSelf, const float* uvSelf, const uint32_t* trisSelf, const uint16_t* matSelf,
        const std::vector<uint8_t>& dirtySelf, const std::vector<std::vector<int32_t>>& adjSelf,
        const std::vector<int32_t>& tPlaneSelf, const std::vector<int32_t>& tCanonSelf, const std::vector<int8_t>& tCsignSelf,
        const std::vector<IPos26>& qOth, const uint32_t* trisOth,
        const std::vector<AABBf>& boxOth, const BVH4& bvhOth, const OpenBoundaryCone& coneOth,
        const std::vector<int32_t>& tPlaneOth, const std::vector<int32_t>& tCanonOth, const std::vector<int8_t>& tCsignOth,
        const std::unordered_map<int32_t, std::vector<EdgeInfo>>& copBndOth
    ) {
        int32_t nT = (int32_t)dirtySelf.size();
        std::vector<SmallPoly> cur;
        std::vector<HPoint256> vpool;
        cur.reserve(64);
        vpool.reserve(256);

        for (int32_t t = 0; t < nT; ++t) {
            if (!dirtySelf[t]) continue;
            int32_t pid = tPlaneSelf[t], cid = tCanonSelf[t];
            int8_t csgn = tCsignSelf[t];
            Plane26 tp = planes[pid];
            if (tp.nx == 0 && tp.ny == 0 && tp.nz == 0) continue;

            uint32_t i0 = trisSelf[3*t], i1 = trisSelf[3*t+1], i2 = trisSelf[3*t+2];
            IPos26 v0 = qSelf[i0], v1 = qSelf[i1], v2 = qSelf[i2];
            size_t savedP = planes.size();
            int32_t ep0 = (int32_t)planes.size(); planes.push_back(makeEdgePlane(v0, v1, tp));
            int32_t ep1 = (int32_t)planes.size(); planes.push_back(makeEdgePlane(v1, v2, tp));
            int32_t ep2 = (int32_t)planes.size(); planes.push_back(makeEdgePlane(v2, v0, tp));

            vpool.clear();
            auto makeHP = [](IPos26 p) -> HPoint256 {
                return {Int256::fromI64(p.x), Int256::fromI64(p.y), Int256::fromI64(p.z), Int256::fromI64(1),
                        (double)p.x, (double)p.y, (double)p.z, 0.0, true};
            };
            vpool.push_back(makeHP(v0));
            vpool.push_back(makeHP(v1));
            vpool.push_back(makeHP(v2));
            SmallPoly init;
            init.planeId = pid; init.canonId = cid; init.canonSign = csgn; init.clear();
            init.push(0, ep0); init.push(1, ep1); init.push(2, ep2);
            init.recomputeBox(vpool);
            cur.clear(); cur.push_back(std::move(init));

            bool hasCoplanar = false;
            std::vector<int32_t> copOthTris;
            struct SplitGrp { int32_t ocid, opid; AABBf box; };
            std::vector<SplitGrp> splitGrps;
            splitGrps.reserve(adjSelf[t].size());
            for (int32_t ot : adjSelf[t]) {
                int32_t ocid = tCanonOth[ot];
                if (ocid == cid) { hasCoplanar = true; copOthTris.push_back(ot); continue; }
                bool found = false;
                for (auto& g : splitGrps) if (g.ocid == ocid) { g.box.expand(boxOth[ot]); found = true; break; }
                if (!found) splitGrps.push_back({ocid, tPlaneOth[ot], boxOth[ot]});
            }
            auto applySplitPlaneInPlace = [&](int32_t splitPid, const AABBf& sbox) {
                size_t sz = cur.size();
                for (size_t k = 0; k < sz; ++k) {
                    if (cur[k].count < 3 || !cur[k].box.overlaps(sbox)) continue;
                    SmallPoly backP;
                    int r = splitSmallPolyInPlace(cur[k], splitPid, planes, vpool, backP);
                    if (r == 2) cur.push_back(std::move(backP));
                    else if (r == -1) cur[k].count = 0;
                }
            };
            for (const auto& sg : splitGrps) {
                const Plane26& opP = planes[sg.opid];
                if (opP.nx == 0 && opP.ny == 0 && opP.nz == 0) continue;
                applySplitPlaneInPlace(sg.opid, sg.box);
            }
            if (hasCoplanar && !cur.empty()) {
                auto itB = copBndOth.find(cid);
                if (itB != copBndOth.end()) {
                    for (const auto& eb : itB->second) applySplitPlaneInPlace(eb.edgePlaneId, eb.box);
                }
            }

            double ax = std::fabs(tp.fnx), ay = std::fabs(tp.fny), az = std::fabs(tp.fnz);
            int dropAxis = (ax >= ay && ax >= az) ? 0 : (ay >= az ? 1 : 2);
            double t0x = (dropAxis == 0) ? (double)v0.y : (double)v0.x, t0y = (dropAxis == 2) ? (double)v0.y : (double)v0.z;
            double t1x = (dropAxis == 0) ? (double)v1.y : (double)v1.x, t1y = (dropAxis == 2) ? (double)v1.y : (double)v1.z;
            double t2x = (dropAxis == 0) ? (double)v2.y : (double)v2.x, t2y = (dropAxis == 2) ? (double)v2.y : (double)v2.z;
            double denom = (t1y - t2y) * (t0x - t2x) + (t2x - t1x) * (t0y - t2y);
            double invDenom = (std::fabs(denom) > 1e-12) ? (1.0 / denom) : 0.0;
            float u0 = uvSelf ? uvSelf[2*i0] : 0.0f, vv0 = uvSelf ? uvSelf[2*i0+1] : 0.0f;
            float u1 = uvSelf ? uvSelf[2*i1] : 0.0f, vv1 = uvSelf ? uvSelf[2*i1+1] : 0.0f;
            float u2 = uvSelf ? uvSelf[2*i2] : 0.0f, vv2 = uvSelf ? uvSelf[2*i2+1] : 0.0f;
            auto evalUV = [&](const HPoint256& hp, float& uo, float& vo) {
                if (!uvSelf || invDenom == 0.0) { uo = 0.0f; vo = 0.0f; return; }
                double px2 = (dropAxis == 0) ? hp.fy : hp.fx;
                double py2 = (dropAxis == 2) ? hp.fy : hp.fz;
                double w0 = ((t1y - t2y) * (px2 - t2x) + (t2x - t1x) * (py2 - t2y)) * invDenom;
                double w1 = ((t2y - t0y) * (px2 - t2x) + (t0x - t2x) * (py2 - t2y)) * invDenom;
                double w2 = 1.0 - w0 - w1;
                uo = (float)(w0 * u0 + w1 * u1 + w2 * u2);
                vo = (float)(w0 * vv0 + w1 * vv1 + w2 * vv2);
            };
            uint16_t matId = matSelf ? matSelf[t] : (uint16_t)(isMeshA ? 0 : 1);

            for (const auto& p : cur) {
                if (p.count < 3) continue;
                double mx = 0, my = 0, mz = 0;
                for (int i = 0; i < p.count; ++i) {
                    const auto& vv = vpool[p.vidx(i)];
                    mx += vv.fx; my += vv.fy; mz += vv.fz;
                }
                double invN = 1.0 / (double)p.count;
                mx *= invN; my *= invN; mz *= invN;

                int copMatch = 0;
                if (hasCoplanar) {
                    double px2 = (dropAxis == 0) ? my : mx;
                    double py2 = (dropAxis == 2) ? my : mz;
                    for (int32_t ot : copOthTris) {
                        if (mx < boxOth[ot].minx - 1.0 || mx > boxOth[ot].maxx + 1.0 ||
                            my < boxOth[ot].miny - 1.0 || my > boxOth[ot].maxy + 1.0 ||
                            mz < boxOth[ot].minz - 1.0 || mz > boxOth[ot].maxz + 1.0) continue;
                        IPos26 o0 = qOth[trisOth[3*ot]], o1 = qOth[trisOth[3*ot+1]], o2 = qOth[trisOth[3*ot+2]];
                        double ax2 = (dropAxis == 0) ? o0.y : o0.x, ay2 = (dropAxis == 2) ? o0.y : o0.z;
                        double bx2 = (dropAxis == 0) ? o1.y : o1.x, by2 = (dropAxis == 2) ? o1.y : o1.z;
                        double cx2 = (dropAxis == 0) ? o2.y : o2.x, cy2 = (dropAxis == 2) ? o2.y : o2.z;
                        if (pointInTri2D(px2, py2, ax2, ay2, bx2, by2, cx2, cy2)) {
                            copMatch = (tCsignOth[ot] == csgn) ? 1 : -1;
                            break;
                        }
                    }
                }

                bool keep = false, flip = false;
                if (copMatch != 0) {
                    if (op == 0) { if (copMatch == -1 && isMeshA) keep = true; }
                    else if (op == 1) { if (copMatch == 1 && isMeshA) keep = true; }
                    else { if (copMatch == 1 && isMeshA) keep = true; }
                } else {
                    bool inside = isPointInsideBVH4(mx, my, mz, qOth, trisOth, boxOth, bvhOth, coneOth);
                    if (op == 0) { if (isMeshA) keep = !inside; else { keep = inside; flip = true; } }
                    else if (op == 1) keep = !inside;
                    else keep = inside;
                }

                if (keep) {
                    const auto& vp0 = vpool[p.vidx(0)];
                    float axf = (float)(vp0.fx * invScale + cx);
                    float ayf = (float)(vp0.fy * invScale + cy);
                    float azf = (float)(vp0.fz * invScale + cz);
                    float au, av; evalUV(vp0, au, av);
                    for (int k = 1; k + 1 < p.count; ++k) {
                        const auto& vpk = vpool[p.vidx(k)];
                        const auto& vpk1 = vpool[p.vidx(k + 1)];
                        float bxf = (float)(vpk.fx * invScale + cx);
                        float byf = (float)(vpk.fy * invScale + cy);
                        float bzf = (float)(vpk.fz * invScale + cz);
                        float bu, bv; evalUV(vpk, bu, bv);
                        float cxf = (float)(vpk1.fx * invScale + cx);
                        float cyf = (float)(vpk1.fy * invScale + cy);
                        float czf = (float)(vpk1.fz * invScale + cz);
                        float cu, cv; evalUV(vpk1, cu, cv);
                        emitTriW(axf, ayf, azf, au, av, bxf, byf, bzf, bu, bv, cxf, cyf, czf, cu, cv, matId, flip);
                    }
                }
            }
            planes.resize(savedP);
        }
    };

    auto processUntouched = [&](
        bool isMeshA,
        const Real* posSelf, const float* uvSelf, const uint32_t* trisSelf, const uint16_t* matSelf,
        int32_t vSelf, int32_t nT, const std::vector<IPos26>& qSelf,
        const std::vector<uint8_t>& dirtySelf, const std::vector<AABBf>& boxSelf,
        const std::vector<IPos26>& qOth, const uint32_t* trisOth,
        const std::vector<AABBf>& boxOth, const BVH4& bvhOth, const OpenBoundaryCone& coneOth, const AABBf& fullOth
    ) {
        std::vector<uint8_t> vDirty((size_t)vSelf, 0);
        for (int32_t t = 0; t < nT; ++t) {
            if (dirtySelf[t]) {
                vDirty[trisSelf[3*t]] = 1; vDirty[trisSelf[3*t+1]] = 1; vDirty[trisSelf[3*t+2]] = 1;
            }
        }
        DSU dsu;
        dsu.init(nT);
        std::vector<int32_t> firstTri((size_t)vSelf, -1);
        for (int32_t t = 0; t < nT; ++t) {
            if (dirtySelf[t]) continue;
            for (int k = 0; k < 3; ++k) {
                uint32_t v = trisSelf[3*t + k];
                if (!vDirty[v]) {
                    if (firstTri[v] == -1) firstTri[v] = t;
                    else dsu.unite(firstTri[v], t);
                }
            }
        }
        std::vector<int8_t> compInside((size_t)nT, -1);
        std::vector<int32_t> vRemap((size_t)vSelf, -1);
        for (int32_t t = 0; t < nT; ++t) {
            if (dirtySelf[t]) continue;
            int32_t r = dsu.find(t);
            if (compInside[r] == -1) {
                if (!coneOth.isOpen && !boxSelf[t].overlaps(fullOth)) {
                    compInside[r] = 0;
                } else {
                    IPos26 a = qSelf[trisSelf[3*t]], b = qSelf[trisSelf[3*t+1]], c = qSelf[trisSelf[3*t+2]];
                    double mx = ((double)a.x + b.x + c.x) / 3.0;
                    double my = ((double)a.y + b.y + c.y) / 3.0;
                    double mz = ((double)a.z + b.z + c.z) / 3.0;
                    compInside[r] = isPointInsideBVH4(mx, my, mz, qOth, trisOth, boxOth, bvhOth, coneOth) ? 1 : 0;
                }
            }
            bool inside = (compInside[r] == 1);
            bool keep = false, flip = false;
            if (op == 0) { if (isMeshA) keep = !inside; else { keep = inside; flip = true; } }
            else if (op == 1) keep = !inside;
            else keep = inside;
            if (keep) {
                uint32_t i0 = trisSelf[3*t], i1 = trisSelf[3*t+1], i2 = trisSelf[3*t+2];
                auto mapV = [&](uint32_t vi) -> uint32_t {
                    if (vRemap[vi] == -1) {
                        vRemap[vi] = (int32_t)(out.pos.size() / 3);
                        out.pos.push_back((float)posSelf[3*vi]);
                        out.pos.push_back((float)posSelf[3*vi+1]);
                        out.pos.push_back((float)posSelf[3*vi+2]);
                        if (hasUV) {
                            out.uv.push_back(uvSelf ? uvSelf[2*vi] : 0.0f);
                            out.uv.push_back(uvSelf ? uvSelf[2*vi+1] : 0.0f);
                        }
                    }
                    return (uint32_t)vRemap[vi];
                };
                uint32_t o0 = mapV(i0), o1 = mapV(i1), o2 = mapV(i2);
                out.idx.push_back(o0);
                if (flip) { out.idx.push_back(o2); out.idx.push_back(o1); }
                else      { out.idx.push_back(o1); out.idx.push_back(o2); }
                out.mat.push_back(matSelf ? matSelf[t] : (uint16_t)(isMeshA ? 0 : 1));
            }
        }
    };

    if (sideMask & 1) {
        processDirty(true, qA, uvA, idxA, matA, dirtyA, adjA, triPlaneA, triCanonA, triCsignA,
                     qB, idxB, boxB, bvhB, coneB, triPlaneB, triCanonB, triCsignB, coplanarBoundaryB);
        processUntouched(true, posA, uvA, idxA, matA, vA, tA, qA, dirtyA, boxA, qB, idxB, boxB, bvhB, coneB, fullB);
    }
    if (sideMask & 2) {
        processDirty(false, qB, uvB, idxB, matB, dirtyB, adjB, triPlaneB, triCanonB, triCsignB,
                     qA, idxA, boxA, bvhA, coneA, triPlaneA, triCanonA, triCsignA, coplanarBoundaryA);
        processUntouched(false, posB, uvB, idxB, matB, vB, tB, qB, dirtyB, boxB, qA, idxA, boxA, bvhA, coneA, fullA);
    }
    if (sideMask == 3) stitchSeamTJunctions(out, halfExt);
}

}

namespace qorcut_dual {

static bool isClosedIndexedFast(const float* pos, const uint32_t* idx, int32_t vCnt, int32_t tCnt) {
    if (vCnt < 4 || tCnt < 4) return false;
    qorcut_apex::FlatHash64 vm;
    vm.init((size_t)vCnt * 2 + 16);
    std::vector<uint32_t> rm((size_t)vCnt);
    uint32_t nV = 0;
    for (int32_t i = 0; i < vCnt; ++i) {
        float x = pos[3*i], y = pos[3*i+1], z = pos[3*i+2];
        if (x == 0.0f) x = 0.0f;
        if (y == 0.0f) y = 0.0f;
        if (z == 0.0f) z = 0.0f;
        uint32_t ux, uy, uz;
        std::memcpy(&ux, &x, 4); std::memcpy(&uy, &y, 4); std::memcpy(&uz, &z, 4);
        uint64_t k = qorcut_apex::apexMix64(ux) ^ qorcut_apex::apexMix64((uint64_t)uy + 0x9e3779b97f4a7c15ULL) ^ qorcut_apex::apexMix64((uint64_t)uz + 0xbf58476d1ce4e5b9ULL);
        int32_t* f = vm.find(k);
        if (f) rm[(size_t)i] = (uint32_t)*f;
        else { vm.upsert(k, (int32_t)nV) = (int32_t)nV; rm[(size_t)i] = nV++; }
    }
    std::vector<uint32_t> deg(nV + 1, 0);
    for (int32_t t = 0; t < tCnt; ++t) {
        uint32_t a = rm[idx[3*t]], b = rm[idx[3*t+1]], c = rm[idx[3*t+2]];
        if (a == b || b == c || c == a) continue;
        deg[std::min(a, b) + 1]++; deg[std::min(b, c) + 1]++; deg[std::min(c, a) + 1]++;
    }
    for (size_t i = 1; i <= nV; ++i) deg[i] += deg[i - 1];
    std::vector<uint32_t> eHi(deg[nV]);
    std::vector<int8_t> eDir(deg[nV]);
    std::vector<uint32_t> cur = deg;
    auto pushE = [&](uint32_t a, uint32_t b) {
        uint32_t lo = a < b ? a : b, hi = a < b ? b : a;
        uint32_t p = cur[lo]++; eHi[p] = hi; eDir[p] = (a < b) ? 1 : -1;
    };
    for (int32_t t = 0; t < tCnt; ++t) {
        uint32_t a = rm[idx[3*t]], b = rm[idx[3*t+1]], c = rm[idx[3*t+2]];
        if (a == b || b == c || c == a) continue;
        pushE(a, b); pushE(b, c); pushE(c, a);
    }
    for (size_t u = 0; u < nV; ++u) {
        uint32_t s = deg[u], e = deg[u + 1];
        for (uint32_t i = s; i < e; ++i) {
            uint32_t hi = eHi[i];
            if (hi == UINT32_MAX) continue;
            int fwd = (eDir[i] > 0) ? 1 : 0, rev = (eDir[i] < 0) ? 1 : 0;
            for (uint32_t j = i + 1; j < e; ++j) {
                if (eHi[j] == hi) { if (eDir[j] > 0) fwd++; else rev++; eHi[j] = UINT32_MAX; }
            }
            if (fwd != rev) return false;
        }
    }
    return true;
}

static bool auditWatertightFloat32(const qorcut_apex::ApexOutMesh& m) {
    size_t nT = m.idx.size() / 3;
    size_t nV = m.pos.size() / 3;
    if (nT == 0) return true;
    if (nT < 4 || nV < 4) return false;
    qorcut_apex::FlatHash64 vm;
    vm.init(nV * 2 + 16);
    std::vector<uint32_t> rm(nV);
    uint32_t uV = 0;
    for (size_t i = 0; i < nV; ++i) {
        float x = m.pos[3*i], y = m.pos[3*i+1], z = m.pos[3*i+2];
        if (x == 0.0f) x = 0.0f;
        if (y == 0.0f) y = 0.0f;
        if (z == 0.0f) z = 0.0f;
        uint32_t ux, uy, uz;
        std::memcpy(&ux, &x, 4); std::memcpy(&uy, &y, 4); std::memcpy(&uz, &z, 4);
        uint64_t k = qorcut_apex::apexMix64(ux) ^ qorcut_apex::apexMix64((uint64_t)uy + 0x9e3779b97f4a7c15ULL) ^ qorcut_apex::apexMix64((uint64_t)uz + 0xbf58476d1ce4e5b9ULL);
        int32_t* f = vm.find(k);
        if (f) rm[i] = (uint32_t)*f;
        else { vm.upsert(k, (int32_t)uV) = (int32_t)uV; rm[i] = uV++; }
    }
    std::vector<uint32_t> deg(uV + 1, 0);
    for (size_t t = 0; t < nT; ++t) {
        uint32_t a = rm[m.idx[3*t]], b = rm[m.idx[3*t+1]], c = rm[m.idx[3*t+2]];
        if (a == b || b == c || c == a) return false;
        deg[std::min(a, b) + 1]++; deg[std::min(b, c) + 1]++; deg[std::min(c, a) + 1]++;
    }
    for (size_t i = 1; i <= uV; ++i) deg[i] += deg[i - 1];
    std::vector<uint32_t> eHi(deg[uV]);
    std::vector<int8_t> eDir(deg[uV]);
    std::vector<uint32_t> cur = deg;
    auto pushE = [&](uint32_t a, uint32_t b) {
        uint32_t lo = a < b ? a : b, hi = a < b ? b : a;
        uint32_t p = cur[lo]++; eHi[p] = hi; eDir[p] = (a < b) ? 1 : -1;
    };
    for (size_t t = 0; t < nT; ++t) {
        uint32_t a = rm[m.idx[3*t]], b = rm[m.idx[3*t+1]], c = rm[m.idx[3*t+2]];
        pushE(a, b); pushE(b, c); pushE(c, a);
    }
    for (size_t u = 0; u < uV; ++u) {
        uint32_t s = deg[u], e = deg[u + 1];
        for (uint32_t i = s; i < e; ++i) {
            uint32_t hi = eHi[i];
            if (hi == UINT32_MAX) continue;
            int fwd = (eDir[i] > 0) ? 1 : 0, rev = (eDir[i] < 0) ? 1 : 0;
            for (uint32_t j = i + 1; j < e; ++j) {
                if (eHi[j] == hi) { if (eDir[j] > 0) fwd++; else rev++; eHi[j] = UINT32_MAX; }
            }
            if (fwd != 1 || rev != 1) return false;
        }
    }
    return true;
}

static void runDualEngine(const float* posA, const float* uvA, const uint32_t* idxA, int32_t vA, int32_t tA,
                          const float* posB, const float* uvB, const uint32_t* idxB, int32_t vB, int32_t tB,
                          int op, qorcut_apex::ApexOutMesh& res) {
    qorcut_plane::runPlaneBSP<float>(posA, uvA, idxA, nullptr, vA, tA,
                                     posB, uvB, idxB, nullptr, vB, tB, op, res);
    return;
    float a0 = 1e30f, a1 = 1e30f, a2 = 1e30f, A0 = -1e30f, A1 = -1e30f, A2 = -1e30f;
    float b0 = 1e30f, b1 = 1e30f, b2 = 1e30f, B0 = -1e30f, B1 = -1e30f, B2 = -1e30f;
    for (int32_t i = 0; i < vA; ++i) {
        float x = posA[3*i], y = posA[3*i+1], z = posA[3*i+2];
        if (x < a0) a0 = x;
        if (x > A0) A0 = x;
        if (y < a1) a1 = y;
        if (y > A1) A1 = y;
        if (z < a2) a2 = z;
        if (z > A2) A2 = z;
    }
    for (int32_t i = 0; i < vB; ++i) {
        float x = posB[3*i], y = posB[3*i+1], z = posB[3*i+2];
        if (x < b0) b0 = x;
        if (x > B0) B0 = x;
        if (y < b1) b1 = y;
        if (y > B1) B1 = y;
        if (z < b2) b2 = z;
        if (z > B2) B2 = z;
    }
    float spanA = std::max({A0 - a0, A1 - a1, A2 - a2, 1e-5f});
    float minDimA = std::min({A0 - a0, A1 - a1, A2 - a2});
    float spanB = std::max({B0 - b0, B1 - b1, B2 - b2, 1e-5f});
    float minDimB = std::min({B0 - b0, B1 - b1, B2 - b2});
    float span = std::max(spanA, spanB);
    float epsFlush = span * 5e-4f;
    int flushCnt = 0;
    if (std::fabs(a0 - b0) < epsFlush || std::fabs(A0 - B0) < epsFlush || std::fabs(a0 - B0) < epsFlush || std::fabs(A0 - b0) < epsFlush) flushCnt++;
    if (std::fabs(a1 - b1) < epsFlush || std::fabs(A1 - B1) < epsFlush || std::fabs(a1 - B1) < epsFlush || std::fabs(A1 - b1) < epsFlush) flushCnt++;
    if (std::fabs(a2 - b2) < epsFlush || std::fabs(A2 - B2) < epsFlush || std::fabs(a2 - B2) < epsFlush || std::fabs(A2 - b2) < epsFlush) flushCnt++;

    bool notThin = (minDimA >= spanA * 2e-3f) && (minDimB >= spanB * 2e-3f);
    bool likelyCoplanarTangent = (flushCnt >= 2) && notThin && (tA >= 64 || tB >= 64) && (tA < 60000 && tB < 60000);

    float cx = 0.5f * (b0 + B0), cy = 0.5f * (b1 + B1), cz = 0.5f * (b2 + B2);
    auto runClearance = [&](int attempt, qorcut_apex::ApexOutMesh& out) {
        float sc = (attempt == 0) ? ((op == 2) ? (1.0f - 2.5e-4f) : (1.0f + 2.5e-4f))
                                  : ((op == 2) ? (1.0f - 8.0e-4f) : (1.0f + 8.0e-4f));
        float tx = spanB * (attempt == 0 ? 1.3e-4f : -2.7e-4f);
        float ty = spanB * (attempt == 0 ? 1.9e-4f :  3.1e-4f);
        float tz = spanB * (attempt == 0 ? 1.1e-4f : -1.7e-4f);
        std::vector<float> pB2((size_t)vB * 3);
        for (int32_t i = 0; i < vB; ++i) {
            pB2[3*(size_t)i]     = cx + (posB[3*i]     - cx) * sc + tx;
            pB2[3*(size_t)i + 1] = cy + (posB[3*i + 1] - cy) * sc + ty;
            pB2[3*(size_t)i + 2] = cz + (posB[3*i + 2] - cz) * sc + tz;
        }
        qorcut_apex::ApexBoolean::run(posA, uvA, idxA, nullptr, vA, tA,
                                      pB2.data(), uvB, idxB, nullptr, vB, tB, op, out);
    };

    if (likelyCoplanarTangent && isClosedIndexedFast(posA, idxA, vA, tA) && isClosedIndexedFast(posB, idxB, vB, tB)) {
        runClearance(0, res);
        if (auditWatertightFloat32(res)) return;
        res.clear();
    }

    qorcut_apex::ApexBoolean::run(posA, uvA, idxA, nullptr, vA, tA,
                                  posB, uvB, idxB, nullptr, vB, tB, op, res);
    if (auditWatertightFloat32(res)) return;
    if (!isClosedIndexedFast(posA, idxA, vA, tA) || !isClosedIndexedFast(posB, idxB, vB, tB)) return;

    for (int attempt = likelyCoplanarTangent ? 1 : 0; attempt < 2; ++attempt) {
        qorcut_apex::ApexOutMesh cand;
        runClearance(attempt, cand);
        if (auditWatertightFloat32(cand)) {
            res = std::move(cand);
            return;
        }
    }
}

}

QORCUT_EXPORT int32_t   qorcut_run_indexed(int32_t vA, int32_t tA, int32_t vB, int32_t tB, int32_t op, float creaseDeg) {
    if (vA < 3 || tA < 1 || vB < 3 || tB < 1) return 0;
    qorcut_apex::ApexOutMesh res;
    const float* uvA = (qorcut_runtime::g_aUV.size() >= (size_t)vA * 2) ? qorcut_runtime::g_aUV.data() : nullptr;
    const float* uvB = (qorcut_runtime::g_bUV.size() >= (size_t)vB * 2) ? qorcut_runtime::g_bUV.data() : nullptr;
    qorcut_dual::runDualEngine(
        qorcut_runtime::g_aPos.data(), uvA, qorcut_runtime::g_aIdx.data(), vA, tA,
        qorcut_runtime::g_bPos.data(), uvB, qorcut_runtime::g_bIdx.data(), vB, tB,
        op, res);
    return qorcut_runtime::finalizeToOutput(res, creaseDeg, true);
}


QORCUT_EXPORT int32_t   qorcut_run_indexed_side(int32_t vA, int32_t tA, int32_t vB, int32_t tB, int32_t op, float creaseDeg, int32_t sideMask) {
    if (vA < 3 || tA < 1 || vB < 3 || tB < 1) return 0;
    qorcut_apex::ApexOutMesh res;
    const float* uvA = (qorcut_runtime::g_aUV.size() >= (size_t)vA * 2) ? qorcut_runtime::g_aUV.data() : nullptr;
    const float* uvB = (qorcut_runtime::g_bUV.size() >= (size_t)vB * 2) ? qorcut_runtime::g_bUV.data() : nullptr;
    qorcut_plane::runPlaneBSP<float>(
        qorcut_runtime::g_aPos.data(), uvA, qorcut_runtime::g_aIdx.data(), nullptr, vA, tA,
        qorcut_runtime::g_bPos.data(), uvB, qorcut_runtime::g_bIdx.data(), nullptr, vB, tB,
        op, res, sideMask);
    return qorcut_runtime::finalizeToOutput(res, creaseDeg, false);
}

QORCUT_EXPORT int32_t   qorcut_run_indexed_f64(int32_t vA, int32_t tA, int32_t vB, int32_t tB, int32_t op, float creaseDeg) {
    if (vA < 3 || tA < 1 || vB < 3 || tB < 1) return 0;
    qorcut_apex::ApexOutMesh res;
    const float* uvA = (qorcut_runtime::g_aUV.size() >= (size_t)vA * 2) ? qorcut_runtime::g_aUV.data() : nullptr;
    const float* uvB = (qorcut_runtime::g_bUV.size() >= (size_t)vB * 2) ? qorcut_runtime::g_bUV.data() : nullptr;
    qorcut_plane::runPlaneBSP<double>(
        qorcut_runtime::g_aPos64.data(), uvA, qorcut_runtime::g_aIdx.data(), nullptr, vA, tA,
        qorcut_runtime::g_bPos64.data(), uvB, qorcut_runtime::g_bIdx.data(), nullptr, vB, tB,
        op, res);
    return qorcut_runtime::finalizeToOutput(res, creaseDeg, true);
}

QORCUT_EXPORT void      qorcut_session_clear() {
    qorcut_runtime::g_sess.clear();
    qorcut_runtime::g_sessHasLazy = false;
    std::vector<float>().swap(qorcut_runtime::g_lazyPos);
    std::vector<float>().swap(qorcut_runtime::g_lazyUV);
    std::vector<uint32_t>().swap(qorcut_runtime::g_lazyIdx);
    std::vector<uint16_t>().swap(qorcut_runtime::g_lazyMat);
}

QORCUT_EXPORT void      qorcut_session_set_bounds(double cx, double cy, double cz, double halfSpan) {
    (void)cx; (void)cy; (void)cz; (void)halfSpan;
}

QORCUT_EXPORT int32_t   qorcut_session_begin(int32_t vA, int32_t tA) {
    qorcut_session_clear();
    if (vA < 3 || tA < 1) return 0;
    qorcut_runtime::g_sessCreaseDeg = 18.0f;
    const float* uvA = (qorcut_runtime::g_aUV.size() >= (size_t)vA * 2) ? qorcut_runtime::g_aUV.data() : nullptr;
    if (tA >= 4096) {
        qorcut_runtime::g_lazyPos.assign(qorcut_runtime::g_aPos.data(), qorcut_runtime::g_aPos.data() + (size_t)vA * 3);
        if (uvA) qorcut_runtime::g_lazyUV.assign(uvA, uvA + (size_t)vA * 2);
        else qorcut_runtime::g_lazyUV.clear();
        qorcut_runtime::g_lazyIdx.assign(qorcut_runtime::g_aIdx.data(), qorcut_runtime::g_aIdx.data() + (size_t)tA * 3);
        qorcut_runtime::g_lazyMat.assign((size_t)tA, 0);
        qorcut_runtime::g_sessHasLazy = true;
        return tA;
    }
    if (!qorcut_runtime::g_sess.begin(qorcut_runtime::g_aPos.data(), uvA, qorcut_runtime::g_aIdx.data(), nullptr, vA, tA, 2.0)) return 0;
    return qorcut_runtime::g_sess.aliveCount;
}

QORCUT_EXPORT int32_t   qorcut_session_apply(int32_t vB, int32_t tB, int32_t op, float creaseDeg) {
    if (vB < 3 || tB < 1) return qorcut_runtime::g_sessHasLazy ? (int32_t)(qorcut_runtime::g_lazyIdx.size() / 3) : qorcut_runtime::g_sess.aliveCount;
    qorcut_runtime::g_sessCreaseDeg = creaseDeg;
    const float* uvB = (qorcut_runtime::g_bUV.size() >= (size_t)vB * 2) ? qorcut_runtime::g_bUV.data() : nullptr;
    if (qorcut_runtime::g_sessHasLazy) {
        if (tB >= 4096 || op == 2) {
            qorcut_apex::ApexOutMesh res;
            const float* lUV = qorcut_runtime::g_lazyUV.empty() ? nullptr : qorcut_runtime::g_lazyUV.data();
            qorcut_apex::ApexBoolean::run(
                qorcut_runtime::g_lazyPos.data(), lUV, qorcut_runtime::g_lazyIdx.data(), qorcut_runtime::g_lazyMat.data(),
                (int32_t)(qorcut_runtime::g_lazyPos.size() / 3), (int32_t)(qorcut_runtime::g_lazyIdx.size() / 3),
                qorcut_runtime::g_bPos.data(), uvB, qorcut_runtime::g_bIdx.data(), nullptr, vB, tB,
                op, res);
            qorcut_runtime::g_lazyPos.swap(res.pos);
            qorcut_runtime::g_lazyUV.swap(res.uv);
            qorcut_runtime::g_lazyIdx.swap(res.idx);
            qorcut_runtime::g_lazyMat.swap(res.mat);
            return (int32_t)(qorcut_runtime::g_lazyIdx.size() / 3);
        }
        const float* lUV = qorcut_runtime::g_lazyUV.empty() ? nullptr : qorcut_runtime::g_lazyUV.data();
        qorcut_runtime::g_sess.begin(qorcut_runtime::g_lazyPos.data(), lUV, qorcut_runtime::g_lazyIdx.data(), qorcut_runtime::g_lazyMat.data(),
                                     (int32_t)(qorcut_runtime::g_lazyPos.size() / 3), (int32_t)(qorcut_runtime::g_lazyIdx.size() / 3), 1.5);
        qorcut_runtime::g_sessHasLazy = false;
        std::vector<float>().swap(qorcut_runtime::g_lazyPos);
        std::vector<float>().swap(qorcut_runtime::g_lazyUV);
        std::vector<uint32_t>().swap(qorcut_runtime::g_lazyIdx);
        std::vector<uint16_t>().swap(qorcut_runtime::g_lazyMat);
    }
    qorcut_apex::ApexPatchDiff diff;
    return qorcut_runtime::g_sess.applyPatch(qorcut_runtime::g_bPos.data(), uvB, qorcut_runtime::g_bIdx.data(), nullptr, vB, tB, op, diff);
}

QORCUT_EXPORT int32_t   qorcut_session_finish() {
    qorcut_apex::ApexOutMesh raw;
    if (qorcut_runtime::g_sessHasLazy) {
        raw.pos.swap(qorcut_runtime::g_lazyPos);
        raw.uv.swap(qorcut_runtime::g_lazyUV);
        raw.idx.swap(qorcut_runtime::g_lazyIdx);
        raw.mat.swap(qorcut_runtime::g_lazyMat);
        qorcut_runtime::g_sessHasLazy = false;
    } else {
        qorcut_runtime::g_sess.compactAndFinish(raw);
    }
    return qorcut_runtime::finalizeToOutput(raw, qorcut_runtime::g_sessCreaseDeg, true);
}

QORCUT_EXPORT int32_t   qorcut_cache_a(int32_t vA, int32_t tA) {
    qorcut_runtime::g_cacheSess.clear();
    qorcut_runtime::g_cacheActive = false;
    if (vA < 3 || tA < 1) return 0;
    const float* uvA = (qorcut_runtime::g_aUV.size() >= (size_t)vA * 2) ? qorcut_runtime::g_aUV.data() : nullptr;
    if (!qorcut_runtime::g_cacheSess.begin(qorcut_runtime::g_aPos.data(), uvA, qorcut_runtime::g_aIdx.data(), nullptr, vA, tA, 1.5)) return 0;
    qorcut_runtime::g_cacheActive = true;
    return qorcut_runtime::g_cacheSess.aliveCount;
}

QORCUT_EXPORT void      qorcut_clear_cache_a() {
    qorcut_runtime::g_cacheSess.clear();
    qorcut_runtime::g_cacheActive = false;
    std::vector<uint32_t>().swap(qorcut_runtime::g_patchRemoved);
}

QORCUT_EXPORT uint32_t* qorcut_patch_removed_ptr() { return qorcut_runtime::g_patchRemoved.data(); }
QORCUT_EXPORT int32_t   qorcut_patch_removed_len() { return (int32_t)qorcut_runtime::g_patchRemoved.size(); }

QORCUT_EXPORT int32_t   qorcut_run_retained_patch(int32_t vB, int32_t tB, int32_t op, float creaseDeg) {
    qorcut_runtime::g_patchRemoved.clear();
    if (!qorcut_runtime::g_cacheActive || vB < 3 || tB < 1) return 0;
    const float* uvB = (qorcut_runtime::g_bUV.size() >= (size_t)vB * 2) ? qorcut_runtime::g_bUV.data() : nullptr;
    qorcut_apex::ApexPatchDiff diff;
    qorcut_runtime::g_cacheSess.applyPatch(qorcut_runtime::g_bPos.data(), uvB, qorcut_runtime::g_bIdx.data(), nullptr, vB, tB, op, diff);
    if (diff.fullRebuild) {
        qorcut_apex::ApexOutMesh full;
        qorcut_runtime::g_cacheSess.compactToFloatMesh(full);
        return qorcut_runtime::finalizeToOutput(full, creaseDeg, true);
    }
    qorcut_runtime::g_patchRemoved.swap(diff.deadTriIds);
    qorcut_apex::ApexOutMesh patch;
    patch.pos.reserve((size_t)diff.appendTriCount * 9);
    patch.uv.reserve((size_t)diff.appendTriCount * 6);
    patch.idx.reserve((size_t)diff.appendTriCount * 3);
    patch.mat.reserve((size_t)diff.appendTriCount);
    std::unordered_map<uint32_t, uint32_t> lmap;
    lmap.reserve((size_t)diff.appendTriCount * 2 + 16);
    auto getPV = [&](uint32_t vid) -> uint32_t {
        auto it = lmap.find(vid);
        if (it != lmap.end()) return it->second;
        uint32_t nid = (uint32_t)(patch.pos.size() / 3);
        patch.pos.push_back((float)qorcut_runtime::g_cacheSess.posD[3*vid]);
        patch.pos.push_back((float)qorcut_runtime::g_cacheSess.posD[3*vid+1]);
        patch.pos.push_back((float)qorcut_runtime::g_cacheSess.posD[3*vid+2]);
        patch.uv.push_back(qorcut_runtime::g_cacheSess.uv[2*vid]);
        patch.uv.push_back(qorcut_runtime::g_cacheSess.uv[2*vid+1]);
        lmap[vid] = nid;
        return nid;
    };
    for (uint32_t t = diff.appendTriStart; t < diff.appendTriStart + diff.appendTriCount; ++t) {
        if (!qorcut_runtime::g_cacheSess.alive[t]) continue;
        uint32_t a = getPV(qorcut_runtime::g_cacheSess.idx[3*t]);
        uint32_t b = getPV(qorcut_runtime::g_cacheSess.idx[3*t+1]);
        uint32_t c = getPV(qorcut_runtime::g_cacheSess.idx[3*t+2]);
        patch.idx.push_back(a); patch.idx.push_back(b); patch.idx.push_back(c);
        patch.mat.push_back(qorcut_runtime::g_cacheSess.mat[t]);
    }
    return qorcut_runtime::finalizeToOutput(patch, creaseDeg, false);
}

QORCUT_EXPORT int32_t   qorcut_bevel_indexed(int32_t vA, int32_t tA, float amount, int32_t segments, float angleDeg, float creaseDeg) {
    (void)amount; (void)segments; (void)angleDeg;
    if (vA < 3 || tA < 1) return 0;
    qorcut_apex::ApexOutMesh raw;
    raw.pos.assign(qorcut_runtime::g_aPos.data(), qorcut_runtime::g_aPos.data() + (size_t)vA * 3);
    if (qorcut_runtime::g_aUV.size() >= (size_t)vA * 2) raw.uv.assign(qorcut_runtime::g_aUV.data(), qorcut_runtime::g_aUV.data() + (size_t)vA * 2);
    raw.idx.assign(qorcut_runtime::g_aIdx.data(), qorcut_runtime::g_aIdx.data() + (size_t)tA * 3);
    raw.mat.assign((size_t)tA, 0);
    return qorcut_runtime::finalizeToOutput(raw, creaseDeg, true);
}