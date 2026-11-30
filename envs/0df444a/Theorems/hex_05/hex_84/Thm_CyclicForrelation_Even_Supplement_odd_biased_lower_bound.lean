-- Prove2me | Theorems.hex_05.hex_84.Thm_CyclicForrelation_Even_Supplement_odd_biased_lower_bound
-- name    : CyclicForrelation.Even.Supplement.odd_biased_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:36:57.218858+00:00
-- url     : https://prove2.me/theorems/058434fd-000a-554d-a447-ae6c5d83c731
-- title:
--   Eq. (25): $N^{m-1}\le2304\,\varepsilon^2(q/m)^m$
-- statement:
--   Let $m\ge2$ and $\sqrt{3/N}\le\varepsilon\le1/16$. If a nonadaptive randomized algorithm with total cost at most $q$ estimates $T_{2m+1}$ to additive error $\varepsilon$ with success probability at least $2/3$ on every input, then
--   $$N^{m-1}\le 2304\,\varepsilon^2\Big(\frac qm\Big)^m .$$
--
--   Taking $m$-th roots gives Eq. (25), $q=\Omega(mN^{1-1/m}\varepsilon^{-2/m})$ with the explicit constant $q\ge \frac m{48}N^{1-1/m}\varepsilon^{-2/m}$ for $m\ge2$.
-- source:
--   Yuxin Zhang and Changpeng Shao, Exponential quantum-classical query separations for cyclic Forrelation, STOC 2027 submission #333, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/333.pdf, p. 16, Eq. (25).

import Definitions.hex_78.hex_d0.Def_CyclicForrelation_Even_complexity
import Definitions.hex_ab.hex_90.Def_CyclicForrelation_Even_Supplement_quadraticCap

namespace CyclicForrelation.Even.Supplement

/-- Eq. (25), before taking m-th roots: for √(3/N) ≤ ε ≤ 1/16, any nonadaptive algorithm of cost
q estimating T_{2m+1} to accuracy ε with success 2/3 satisfies N^(m-1) ≤ 2304 ε² (q/m)^m. -/
theorem odd_biased_lower_bound (n m : ℕ) (hm : 2 ≤ m) (ε : ℝ) (hε : 0 < ε) (hε16 : ε ≤ 1 / 16)
    (hεN : 3 ≤ (cubeSize n : ℝ) * ε ^ 2) (q : ℕ) (hq : Achievable n (2 * m + 1) ε (2 / 3) q) :
    (cubeSize n : ℝ) ^ (m - 1) ≤ 2304 * ε ^ 2 * ((q : ℝ) / m) ^ m := by sorry

end CyclicForrelation.Even.Supplement
