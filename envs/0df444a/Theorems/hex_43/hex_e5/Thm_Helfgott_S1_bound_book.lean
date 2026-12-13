-- Prove2me | Theorems.hex_43.hex_e5.Thm_Helfgott_S1_bound_book
-- name    : Helfgott.S1_bound_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T03:56:21.77735+00:00
-- url     : https://prove2.me/theorems/43e57590-10bd-52a3-8ae1-71a0de4a4de0
-- title:
--   Helfgott.S1_bound_book
-- statement:
--   Let $x>0$, $W>0$ and $U\ge 1$. The smooth sum $S_1(U,W)$ is bounded by $\frac{x}{W}H_2\big(\frac{x}{WU}\big) + 1.27\,\zeta(3/2)^3\,\frac{x^{3/2}}{W^{3/2}U}$. This is [H, (5.34)]: the second-moment estimate for $\sum_{d}\mu(d)$ on the minor arcs, obtained from the $\zeta$-sum over odd $d$ and the divisor bound; it is the input that lets the Type II pointwise bound be turned into the explicit integrand $G$.

import Mathlib
import Definitions.hex_63.hex_4c.Def_V2T33_TIIDefs2
import Definitions.hex_f2.hex_14.Def_V2T36d_H2Bound

open Real

namespace Helfgott

/-- **[H, (5.34)]**: `S₁(U, W) ≤ (x/W) H₂(x/(WU)) + 1.27 ζ(3/2)³ x^{3/2}/(W^{3/2} U)`. -/
theorem S1_bound_book {x U W : ℝ} (hx : 0 < x) (hW : 0 < W) (hU : 1 ≤ U) :
    TernaryGoldbach.MinorArcs.S1 x U W ≤ x / W * TernaryGoldbach.MinorArcs.H2 (x / (W * U)) +
      1.27 * (riemannZeta (3 / 2)).re ^ 3 * x ^ (3 / 2 : ℝ) / (W ^ (3 / 2 : ℝ) * U) := by sorry

end Helfgott
