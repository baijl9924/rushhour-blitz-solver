import posix

_R2R = (0b111100 << 12, 0b111000 << 12, 0b110000 << 12, 0b100000 << 12, 0)


def _solve_one(b, off):
  r2 = off + 14; a0 = b.index(65, r2, r2 + 6) - r2
  if a0 == 4: return 0
  dot = 1; pv = 0
  for j in range(r2 + a0 + 2, r2 + 6):
    ch = b[j]
    if ch != 46:
      dot = 0
      if ch == pv: return -1
      pv = ch
    else: pv = 0
  if dot: return 4 - a0

  f1 = [0] * 26; f2 = [0] * 26; cn = [0] * 26
  for r in range(6):
    bs = off + r * 7; rb = r * 6 + 1
    for c in range(6):
      ch = b[bs + c]
      if ch != 46:
        k = ch - 65; nk = cn[k]
        if not nk: f1[k] = rb + c
        elif nk == 1: f2[k] = rb + c
        cn[k] = nk + 1
  cars = []
  for k in range(26):
    ck = cn[k]
    if ck:
      r1, c1 = divmod(f1[k] - 1, 6)
      cars.append((1, r1, c1, ck) if f2[k] - f1[k] == 1 else (0, c1, r1, ck))

  n = len(cars); lo = [0] * n; hi = [6 - c[3] for c in cars]
  hl = [[] for _ in range(6)]; vl = [[] for _ in range(6)]
  for i, (ih, l, p, ln) in enumerate(cars): (hl if ih else vl)[l].append((p, i))
  lns = [x for x in hl + vl if len(x) > 1]
  for x in lns: x.sort()

  while True:
    ch = 0
    for x in lns:
      ll = len(x)
      for j in range(1, ll):
        pi, ci = x[j - 1][1], x[j][1]; nv = lo[pi] + cars[pi][3]
        if nv > lo[ci]: lo[ci] = nv; ch = 1
      for j in range(ll - 2, -1, -1):
        ci, ni = x[j][1], x[j + 1][1]; nv = hi[ni] - cars[ci][3]
        if nv < hi[ci]: hi[ci] = nv; ch = 1
    for i, (ih, l, p, ln) in enumerate(cars):
      for pp in range(hi[i], lo[i] + ln):
        for pj, j in (vl if ih else hl)[pp]:
          if pj < l:
            nv = l - cars[j][3]
            if nv < hi[j]: hi[j] = nv; ch = 1
          else:
            nv = l + 1
            if nv > lo[j]: lo[j] = nv; ch = 1
    if ch: continue
    if hi[0] < 4: return -1
    hr = vr = 0
    for i, (ih, l, p, ln) in enumerate(cars):
      if lo[i] < hi[i]:
        rm = 0
        for pp in range(lo[i], hi[i] + ln): rm |= 1 << (l * 6 + pp if ih else pp * 6 + l)
        if ih: hr |= rm
        else: vr |= rm
    for i in range(1, n):
      if lo[i] == hi[i]: continue
      ih, l, p, ln = cars[i]; im = 0
      for pp in range(p, p + ln): im |= 1 << (l * 6 + pp if ih else pp * 6 + l)
      if im & (vr if ih else hr): continue
      hb = ha = 0
      for pj, j in (hl if ih else vl)[l]:
        if j == i or lo[j] == hi[j]: continue
        if pj < p: hb = 1
        else: ha = 1
      if (not hb or p == hi[i]) and (not ha or p == lo[i]): lo[i] = hi[i] = p; ch = 1
    if not ch: break

  if hi[0] < 4: return -1
  wall = 0; mov = []; rmask = [0] * n
  for i, (ih, l, p, ln) in enumerate(cars):
    if lo[i] == hi[i]:
      for pp in range(p, p + ln): wall |= 1 << (l * 6 + pp if ih else pp * 6 + l)
    else:
      mov.append(i); rm = 0
      for pp in range(lo[i], hi[i] + ln): rm |= 1 << (l * 6 + pp if ih else pp * 6 + l)
      rmask[i] = rm
  comp = [0]; ic = 1; qi = 0
  while qi < len(comp):
    u = comp[qi]; qi += 1; mu = rmask[u]
    for v in mov:
      if not (ic & (1 << v)) and (mu & rmask[v]): ic |= 1 << v; comp.append(v)

  vb_m = 0; alo = lo[0]
  for i in comp:
    if i:
      ih, l, _, ln = cars[i]
      if not ih and l >= alo + 2 and lo[i] <= 2 < hi[i] + ln: vb_m |= 1 << i
  rem_c = sorted((i for i in comp if i), key=lambda i: (cars[i][3], (vb_m >> i) & 1, -(hi[i] - lo[i])))
  bi = []; ki = [0]; nb = 1
  for i in rem_c:
    d = hi[i] - lo[i] + 1
    if nb * d <= 8192: bi.append(i); nb *= d
    else: ki.append(i)

  ab = (1 << nb) - 1; vb = ab; cu = [0] * 36
  bm = []; b0 = 0; st = 1; nbi = len(bi)
  for idx_b, oi in enumerate(bi):
    ih, l, pos, ln = cars[oi]; loi, hii = lo[oi], hi[oi]
    dm = hii - loi + 1; per = st * dm; b0 += (pos - loi) * st
    pm0 = ((1 << st) - 1) * (ab // ((1 << per) - 1))
    cc = {}
    for r in range(dm):
      pm = pm0 << (r * st); p = loi + r
      for pp in range(p, p + ln):
        c = l * 6 + pp if ih else pp * 6 + l
        cc[c] = cc.get(c, 0) | pm
    for c, cm in cc.items():
      u = cu[c]
      if u: vb &= ~(u & cm)
      cu[c] = u | cm
    if idx_b + 1 < nbi: bm.append((st, ab ^ pm, ab ^ pm0))
    else: last_s = st
    st = per
  t = wall
  while t: lb = t & -t; vb &= ~cu[lb.bit_length() - 1]; t ^= lb
  bm = [(s, cf & vb, cb & vb) for s, cf, cb in bm]
  cp = [vb ^ (u & vb) for u in cu]

  nk = len(ki); ks = []; K0 = 0; h0 = 4 - a0
  for j, oi in enumerate(ki):
    ih, l, pos, ln = cars[oi]; loi, hii = lo[oi], hi[oi]
    sh = 3 * j; dl = 1 << sh; K0 |= pos << sh
    oc = [0] * 6; kcm = [vb] * 6; fc = [0] * 6; bc = [0] * 6; fcp = [vb] * 6; bcp = [vb] * 6
    for p in range(loi, hii + 1):
      m = 0; km_ = vb
      for pp in range(p, p + ln):
        c = l * 6 + pp if ih else pp * 6 + l
        m |= 1 << c
        if cu[c]: km_ &= cp[c]
      oc[p] = m; kcm[p] = km_
      if p < hii: ci = l * 6 + p + ln if ih else (p + ln) * 6 + l; fc[p] = 1 << ci; fcp[p] = cp[ci]
      if p > loi: ci = l * 6 + p - 1 if ih else (p - 1) * 6 + l; bc[p] = 1 << ci; bcp[p] = cp[ci]
    df = db = None; cm2 = -1
    if j and ((vb_m >> oi) & 1):
      cc = [0] * 6; cu_ok = (ln == 2 and loi == 0); cd_ok = (hii >= 3)
      for p in range(loi, hii + 1):
        if p <= 2 < p + ln:
          c1 = p if cu_ok else 99; c2 = 3 - p if cd_ok else 99
          cc[p] = c1 if c1 < c2 else c2
      if a0 <= l - 2: h0 += cc[pos]
      df = [1] * 6; db = [1] * 6
      for p in range(loi, hii): df[p] = 1 + cc[p + 1] - cc[p]
      for p in range(loi + 1, hii + 1): db[p] = 1 + cc[p - 1] - cc[p]
      cm2 = l - 2
    ks.append((sh, dl, tuple(oc), tuple(kcm), tuple(fc), tuple(bc), tuple(fcp), tuple(bcp), cm2, tuple(df) if df else None, tuple(db) if db else None))

  c5 = cp[17]; c4 = c5 & cp[16]; c3 = c4 & cp[15]; c2 = c3 & cp[14]
  cr2 = (c2, c3, c4, c5, vb); r2r = _R2R
  kc = {}; kcg = kc.get; rm = {}; rmg = rm.get

  def bld(K):
    ko = wall; cm = vb; ps = []
    for it in ks:
      p = (K >> it[0]) & 7; ps.append(p); ko |= it[2][p]; cm &= it[3][p]
    rm[K] = cm
    ca = ps[0]; km0 = []; km1 = []; km2 = []
    _, _, _, _, fc, bc, fcp, bcp, _, _, _ = ks[0]
    cb = fc[ca]
    if cb and not (ko & cb): km0.append((K + 1, fcp[ca]))
    cb = bc[ca]
    if cb and not (ko & cb): km2.append((K - 1, bcp[ca]))
    for j in range(1, nk):
      _, dl, _, _, fc, bc, fcp, bcp, cm2, df, db = ks[j]; p = ps[j]
      cb = fc[p]
      if cb and not (ko & cb):
        d = df[p] if (df and ca <= cm2) else 1
        (km0 if d == 0 else (km1 if d == 1 else km2)).append((K + dl, fcp[p]))
      cb = bc[p]
      if cb and not (ko & cb):
        d = db[p] if (db and ca <= cm2) else 1
        (km0 if d == 0 else (km1 if d == 1 else km2)).append((K - dl, bcp[p]))
    gm = cr2[ca] if not (ko & r2r[ca]) else 0
    res = (tuple(km0), tuple(km1), tuple(km2), gm); kc[K] = res
    return res

  ib = 1 << b0
  if ib & bld(K0)[3]: return 4 - a0
  b0d = {K0: ib}; b1d = {}; b2d = {}; cf = h0
  while True:
    while not b0d:
      if not b1d and not b2d: return -1
      b0d, b1d, b2d = b1d, b2d, b0d
      cf += 1
    b1g = b1d.get; b2g = b2d.get
    while b0d:
      cur = b0d; b0d = {}; b0g = b0d.get
      for K, bt in cur.items():
        info = kcg(K)
        if info is None: info = bld(K)
        rk = rm[K]; bt &= rk
        if not bt: continue
        km0, km1, km2, gm = info
        if bt & gm: return cf
        rk ^= bt; rm[K] = rk
        if nbi and rk:
          nb_ = (bt << last_s) | (bt >> last_s)
          for s, cf_, cb_ in bm: nb_ |= ((bt & cf_) << s) | ((bt & cb_) >> s)
          nb_ &= rk
          if nb_: b1d[K] = b1g(K, 0) | nb_
        for nK, m2 in km0:
          mv = bt & rmg(nK, -1)
          if mv:
            mv &= m2
            if mv: b0d[nK] = b0g(nK, 0) | mv
        for nK, m2 in km1:
          mv = bt & rmg(nK, -1)
          if mv:
            mv &= m2
            if mv: b1d[nK] = b1g(nK, 0) | mv
        for nK, m2 in km2:
          mv = bt & rmg(nK, -1)
          if mv:
            mv &= m2
            if mv: b2d[nK] = b2g(nK, 0) | mv


def solve_bytes(b: bytes) -> bytes:
  nl = b.index(10)
  T = int(b[:nl]); off = nl + 1
  return ('\n'.join(str(_solve_one(b, off + i * 42)) for i in range(T)) + '\n').encode()


def main():
  e = posix.environ
  id_ = e.get(b'MAKEFUN_INPUT_DIR', b'/input')
  od = e.get(b'MAKEFUN_OUTPUT_DIR', b'/output')
  fl = posix.O_WRONLY | posix.O_CREAT | posix.O_TRUNC
  for fn in posix.listdir(id_):
    if fn.endswith(b'.in'):
      fd = posix.open(id_ + b'/' + fn, 0)
      b = posix.read(fd, 1 << 20); posix.close(fd)
      ofd = posix.open(od + b'/' + fn[:-3] + b'.out', fl, 420)
      posix.write(ofd, solve_bytes(b)); posix.close(ofd)


if __name__ == '__main__':
  main()
