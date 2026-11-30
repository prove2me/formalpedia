-- Prove2me | Theorems.hex_1a.hex_b7.Thm_WeightedThreeSetPacking_Main_appendix_C_singleton_check
-- name    : WeightedThreeSetPacking.Main.appendix_C_singleton_check
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:53:13.826869+00:00
-- url     : https://prove2.me/theorems/1ab7473e-b7d0-5f05-bcae-7acda606a71a
-- title:
--   Appendix C — final-singleton finite check $\Phi_m(x)\ge c$
-- statement:
--   This is the finite verification of the final-singleton program (Appendix C).
--
--   Fix the parameters $a=5433/10000$, $c=773/1250$ and $q=a^2$. For $m\in\{1,2,3\}$ talons with total normalized weight $x\ge 0$, put
--   $$S_m(x)=\Big[\frac{x^2}{m}-1\Big]_+ ,$$
--   the minimum squared blocker mass forced by square local optimality, and let $\beta_{\min}(S)$ be the least possible value of $\sum_{i=1}^{2m} z_i$ over real vectors with $0\le z_i\le q$ and $\sum_i z_i^2\ge S$. If $S_m(x)\le 2mq^2$ (the feasibility range), then the reduced objective
--   $$\Phi_m(x)=m+1-2x+(3-m)(1-a)+a\max\{\beta_{\min}(S_m(x)),\,x-1\}$$
--   satisfies
--   $$\Phi_m(x)\ \ge\ c .$$
--
--   The minima are $\Phi_1(1)=2(1-a)$, $\min\Phi_2>0.7124$ at $S_2(x)=2q^2$, and $\min\Phi_3>0.61856$ at the crossing $x_*\approx1.94833$ on the branch $3q^2\le S_3(x)\le4q^2$; the last margin over $c=0.6184$ is about $1.7\cdot10^{-4}$. This is the one-variable certificate that, combined with Lemmas 4.6 and 4.7, proves Lemma 4.5.
--
--   **Formalization Note** $\beta_{\min}$ is `betaMinimum m S` (an infimum over vectors in $\mathbb R^{2m}$), and $S_m$ is `requiredSquareMass m x`. All constants are exact rationals.
-- source:
--   Tong and Xu, Breaking the √3 Barrier for Maximum Weighted 3-Set Packing, arXiv:2610.10036v1, Appendix C (Singleton Finite Check), pp. 33–35; Table 3; proof of Lemma 4.5, pp. 19–21

import Definitions.hex_37.hex_82.Def_WeightedThreeSetPacking_Main_Analysis

namespace WeightedThreeSetPacking.Main

/-- Tong and Xu, arXiv:2610.10036v1, Appendix C (pp. 33–35): `Φ_m(x) ≥ c`. -/
theorem appendix_C_singleton_check (m : ℕ) (hm : 1 ≤ m ∧ m ≤ 3) (x : ℝ) (hx : 0 ≤ x)
    (hfeas : requiredSquareMass m x ≤ 2 * (m : ℝ) * q ^ 2) :
    c ≤ (m : ℝ) + 1 - 2 * x + (3 - (m : ℝ)) * (1 - a) +
      a * max (betaMinimum m (requiredSquareMass m x)) (x - 1) := by sorry

end WeightedThreeSetPacking.Main
