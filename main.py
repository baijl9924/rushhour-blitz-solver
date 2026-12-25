import posix

_R2R = (0b111100 << 12, 0b111000 << 12, 0b110000 << 12, 0b100000 << 12, 0)
_MT = ((0, 1, 65, 4161, 266305, 17043521, 1090785345), (0, 1, 3, 7, 15, 31, 63))


def _solve_one(b, off):
  r2 = off + 14; a0 = b.index(65, r2, r2 + 6) - r2
  if a0 == 4: return 0
  ex = pv = 0; ok = 1
  for c in range(a0 + 2, 6):
    ch = b[r2 + c]
    if ch > 46:
      if ch == pv: return -1
      pv = ch
      if ok:
        col = b[off + c:off + 42:7]; t = col.index(ch); e = col.rindex(ch)
        if t == 1 == e - t and col[0] == 46: ex += 1
        elif (t != 1 or e != 2) and col[e + 1:4 + e - t].count(46) == 3 - t: ex += 3 - t
        else: ok = 0
    else: pv = 0
  if ok: return 4 - a0 + ex

  d = {}
  for p, ch in enumerate(b[off:off + 41]):
    if ch > 46: d.setdefault(ch, []).append(p)
  mt_ = _MT; cars = []
  for ch in sorted(d):
    ps = d[ch]; p1 = ps[0]; r, c = divmod(p1, 7); ih = ps[1] - p1 == 1
    cars.append((ih, r if ih else c, c if ih else r, len(ps), r * 6 if ih else c, 1 if ih else 6))

  n = len(cars); lo = [0] * n; hi = [6 - c[3] for c in cars]
  ls = ([[] for _ in range(6)], [[] for _ in range(6)])
  for i, c in enumerate(cars): ls[c[0]][c[1]].append((c[2], i))
  lns = [sorted(x) for x in ls[0] + ls[1] if len(x) > 1]
  rm_ = [0] * n

  while True:
    ch = 0
    for x in lns:
      for (_, a), (_, c) in zip(x, x[1:]):
        ln = cars[a][3]
        if lo[a] + ln > lo[c]: lo[c] = lo[a] + ln; ch = 1
        if hi[c] - ln < hi[a]: hi[a] = hi[c] - ln; ch = 1
    for i, c in enumerate(cars):
      ih, l, _, ln, _, _ = c
      for pp in range(hi[i], lo[i] + ln):
        for pj, j in ls[ih ^ 1][pp]:
          if pj < l:
            v = l - cars[j][3]
            if v < hi[j]: hi[j] = v; ch = 1
          elif l + 1 > lo[j]: lo[j] = l + 1; ch = 1
    if ch: continue
    if hi[0] < 4: return -1
    rv = [0, 0]
    for i, (ih, _, _, ln, bs, sc) in enumerate(cars):
      if lo[i] < hi[i]:
        m = mt_[ih][hi[i] - lo[i] + ln] << lo[i] * sc + bs
        rm_[i] = m; rv[ih] |= m
    for i in range(1, n):
      ih, l, p, ln, bs, sc = cars[i]
      if lo[i] < hi[i] and not ((mt_[ih][ln] << p * sc + bs) & rv[ih ^ 1]):
        s = [pj for pj, j in ls[ih][l] if j != i and lo[j] < hi[j]]
        if (p == hi[i] or min(s, default=9) > p) and (p == lo[i] or max(s, default=-1) < p):
          lo[i] = hi[i] = p; ch = 1
    if not ch: break

  wall = 0; mov = []
  for i, (ih, _, p, ln, bs, sc) in enumerate(cars):
    if lo[i] == hi[i]: wall |= mt_[ih][ln] << p * sc + bs
    else: mov.append(i)
  comp = [0]; ic = 1; qi = 0
  while qi < len(comp):
    mu = rm_[comp[qi]]; qi += 1
    for v in mov:
      if not (ic & (1 << v)) and (mu & rm_[v]): ic |= 1 << v; comp.append(v)

  vbm = {i for i in comp[1:] if not cars[i][0] and cars[i][1] >= lo[0] + 2 and lo[i] <= 2 < hi[i] + cars[i][3]}
  bi = []; ki = [0]; nb = 1
  for i in sorted(comp[1:], key=lambda i: (cars[i][3], i in vbm, -(hi[i] - lo[i]))):
    dm = hi[i] - lo[i] + 1
    if nb * dm <= 8192: bi.append(i); nb *= dm
    else: ki.append(i)

  ab = (1 << nb) - 1; vb = ab; cu = [0] * 36; bm = []; b0 = 0; st = 1; nbi = len(bi)
  for idx, oi in enumerate(bi):
    _, _, pos, ln, bs, sc = cars[oi]; loi, hii = lo[oi], hi[oi]
    dm = hii - loi + 1; per = st * dm; b0 += (pos - loi) * st
    pm0 = ((1 << st) - 1) * (ab // ((1 << per) - 1))
    for r in range(dm):
      pm = pm0 << r * st
      for pp in range(loi + r, loi + r + ln):
        c = pp * sc + bs; u = cu[c]
        if u: vb &= ~(u & pm)
        cu[c] = u | pm
    if idx + 1 < nbi: bm.append((st, ab ^ pm, ab ^ pm0))
    else: lst = st
    st = per
  t = wall
  while t: lb = t & -t; vb &= ~cu[lb.bit_length() - 1]; t ^= lb
  bm = [(s, cf & vb, cb & vb) for s, cf, cb in bm]
  cp = [vb ^ (u & vb) if u else None for u in cu]

  ks = []; K0 = h0 = 0
  for j, oi in enumerate(ki):
    ih, l, pos, ln, bs, sc = cars[oi]; loi, hii = lo[oi], hi[oi]
    sh = 3 * j; dl = 1 << sh; K0 |= pos << sh; kp = [None] * 6
    if not j: cc = (4, 3, 2, 1, 0, 0); cm2 = 9; h0 += 4 - pos
    elif oi in vbm:
      cc = [min(p if ln == 2 and not loi else 9, 3 - p if hii > 2 else 9) if p <= 2 < p + ln else 0 for p in range(6)]
      cm2 = l - 2; h0 += cc[pos] if a0 <= cm2 else 0
    else: cc = None; cm2 = -1
    for p in range(loi, hii + 1):
      km_ = vb
      for pp in range(p, p + ln):
        m = cp[pp * sc + bs]
        if m is not None: km_ &= m
      mvs = []
      if p < hii: ci = (p + ln) * sc + bs; mvs.append((dl, 1 << ci, cp[ci], 1 + cc[p + 1] - cc[p] if cc else 1))
      if p > loi: ci = (p - 1) * sc + bs; mvs.append((-dl, 1 << ci, cp[ci], 1 + cc[p - 1] - cc[p] if cc else 1))
      kp[p] = (mt_[ih][ln] << p * sc + bs, None if km_ == vb else km_, mvs)
    ks.append((sh, kp, cm2))

  cr2 = [vb]; m = vb
  for c in (17, 16, 15, 14):
    if cp[c] is not None: m &= cp[c]
    cr2.append(m)
  cr2.reverse(); r2r = _R2R
  kc = {}; kcg = kc.get; rm = {}; rmg = rm.get
  b0d = {K0: 1 << b0}; b1d = {}; b2d = {}; cf = h0
  while True:
    while not b0d:
      if not b1d and not b2d: return -1
      b0d, b1d, b2d = b1d, b2d, b0d; cf += 1
    b1g = b1d.get; b2g = b2d.get
    while b0d:
      cur = b0d; b0d = {}; b0g = b0d.get
      bs_ = (b0d, b1d, b2d); gs_ = (b0g, b1g, b2g)
      for K, bt in cur.items():
        info = kcg(K)
        if info is None:
          ko = wall; cm = vb; ml = []
          for sh, kp, cm2 in ks:
            oc, km_, mvs = kp[(K >> sh) & 7]; ko |= oc; ml.append((cm2, mvs))
            if km_ is not None: cm &= km_
          rm[K] = cm
          if cm:
            ca = K & 7; km = []
            for cm2, mvs in ml:
              for dK, cb, m2, df in mvs:
                if not (ko & cb): km.append((K + dK, m2, df if ca <= cm2 else 1))
            info = (km, cr2[ca] if not (ko & r2r[ca]) else 0)
          else: info = ((), 0)
          kc[K] = info
        rk = rm[K]; bt &= rk
        if not bt: continue
        km, gm = info
        if bt & gm: return cf
        rk ^= bt; rm[K] = rk
        if nbi and rk:
          nb_ = (bt << lst) | (bt >> lst)
          for s, cf_, cb_ in bm: nb_ |= ((bt & cf_) << s) | ((bt & cb_) >> s)
          nb_ &= rk
          if nb_: b1d[K] = b1g(K, 0) | nb_
        for nK, m2, d in km:
          r = rmg(nK)
          mv = (bt if m2 is None else bt & m2) if r is None else (bt & r if r else 0)
          if mv: bs_[d][nK] = gs_[d](nK, 0) | mv


def solve_bytes(b: bytes) -> bytes:
  nl = b.index(10); off = nl + 1
  return ('\n'.join([str(_solve_one(b, off + i * 42)) for i in range(int(b[:nl]))]) + '\n').encode()


def main():
  e = posix.environ
  id_ = e.get(b'MAKEFUN_INPUT_DIR', b'/input'); od = e.get(b'MAKEFUN_OUTPUT_DIR', b'/output')
  fl = posix.O_WRONLY | posix.O_CREAT | posix.O_TRUNC
  for fn in posix.listdir(id_):
    if fn.endswith(b'.in'):
      fd = posix.open(id_ + b'/' + fn, 0); b = posix.read(fd, 1 << 20); posix.close(fd)
      ofd = posix.open(od + b'/' + fn[:-3] + b'.out', fl, 420)
      posix.write(ofd, solve_bytes(b)); posix.close(ofd)
  posix._exit(0)


if __name__ == '__main__':
  main()
