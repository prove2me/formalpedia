-- Prove2me | Theorems.hex_48.hex_5f.Thm_RecoveryStorage3SUM_Tradeoff_space_total
-- name    : RecoveryStorage3SUM.Tradeoff.space_total
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:48:53.990003+00:00
-- url     : https://prove2.me/theorems/485f7f67-d3d8-59fc-8a76-aa6d6cfcfd9c
-- title:
--   Total space of the Fiat–Naor structures: $\widetilde O(n^{2-t/2})$
-- statement:
--   Section 5.1, space complexity.
--
--   Let $n\ge3$ and let $t$ be real, with $T=n^t$. Suppose:
--
--   1. $0\le Lp\le12\,n^2\log^5 n$ (Lemma `Lp_bound`);
--   2. $0\le D\le2\,n^2\log^2 n$, where $D=\sum_{i,r}d_{i,r}^2$ is the total squared load (guaranteed by the load check).
--
--   Then
--   $$\sqrt{\frac{Lp\,D}{T}}+\frac{Lp}{\sqrt T}\le 17\,n^{2-t/2}\log^5 n.$$
--
--   By the Cauchy–Schwarz step (`space_sum`), the left side bounds the total size $\sum_i S_i$ of the Fiat–Naor structures of one partition. The space of the data structure is therefore $\widetilde O(n+n^{2-t/2})$, which is $\widetilde O(n^{2-\varepsilon})$ for $t=2\varepsilon$.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §5.1 (space complexity), pp.13-14

import Mathlib

set_option autoImplicit false

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 5.1, p.14 (space complexity): with `Lp ≤ 12 n² log⁵ n`, the load check
`∑_{i,r} d_{i,r}² ≤ 2 n² log² n` and `T = n^t`, the Cauchy–Schwarz bound
`√(Lp ∑ d² / T) + Lp/√T` is at most `17 n^{2-t/2} log⁵ n`, i.e. `Õ(n^{2-t/2})`. -/
theorem space_total (n t Lp D : ℝ) (hn : 3 ≤ n) (hLp0 : 0 ≤ Lp)
    (hLp : Lp ≤ 12 * n ^ (2 : ℝ) * Real.log n ^ 5) (hD0 : 0 ≤ D)
    (hD : D ≤ 2 * n ^ (2 : ℝ) * Real.log n ^ 2) :
    Real.sqrt (Lp * D / n ^ t) + Lp / Real.sqrt (n ^ t) ≤
      17 * n ^ (2 - t / 2) * Real.log n ^ 5 := by sorry

end RecoveryStorage3SUM.Tradeoff
