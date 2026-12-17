-- Prove2me | Theorems.hex_20.hex_bf.Thm_IncompatRoI_hm_dominance
-- name    : IncompatRoI.hm_dominance
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:20.223831+00:00
-- url     : https://prove2.me/theorems/20bf5208-ad45-5d33-8d74-453527ce2bc8
-- title:
--   Eq. (E18) — for $2\le d\le6$ the robustness bound dominates the HM bound, strictly for non-trivial POVMs
-- statement:
--   Let $A$ have dimension $d$ with $2\le d\le6$ and let $E^X\in\mathcal M(A)$ be a POVM. Then
--   $$\frac1{16}\sup_{x\in X}\big(\|E^x\|+\|1_A-E^x\|-1\big)^2\le\frac{2\big(\sqrt{I(E^X)+1}-1\big)^2}{d-1},$$
--   and the inequality is strict whenever $E^X$ is non-trivial (some $E^x$ is not a multiple of $1_A$).
--
--   In dimensions two to six the disturbance bound of Corollary 1 therefore improves the Heinosaari–Miyadera bound (11).
--
--   Differences from the source:
--   - encoding: I defined as a minimum → the real `sInf` of the same feasible set; reason: the feasible sets are nonempty and bounded below by 0, so `sInf` is the minimum value; attainment is not asserted
--   - generalization: (E18) printed with ⩾ for every POVM → additionally the strict inequality for every non-trivial POVM; reason: the abstract and the introduction (p. 2) claim strict improvement for non-trivial POVMs in dimensions 2 to 6; for non-trivial E the App. F.2 quantity s exceeds 1 and 32 > (d−1)(s+1)² for d ≤ 6, s ≤ √2; the non-strict clause is the printed (E18)
--   - reading: d ⩽ 6 (lower end implicit) → 2 ≤ d ≤ 6; reason: the bound divides by d − 1 and is the bound of Theorem 3 / Corollary 1, stated for d ≥ 2
-- source:
--   arXiv:2605.11924v3, Section 6, dominance over the HM bound for d ⩽ 6 (Eq. (E18)), p. 9

import Mathlib
import Definitions.hex_3e.hex_1d.Def_IncompatRoI_Robustness

open scoped Matrix ComplexOrder

namespace IncompatRoI

/-- arXiv:2605.11924v3, **Section 6, dominance over the HM bound for d ⩽ 6 (Eq. (E18))**, pp. 9,
31. For `2 ≤ d = dim H_A ≤ 6` and every POVM `E^X` on `A`:
`(1/16) sup_x (‖E^x‖ + ‖1_A - E^x‖ - 1)² ≤ 2 (√(I(E) + 1) - 1)² / (d - 1)`, strictly if `E` is
non-trivial. -/
theorem hm_dominance {A X : Type} [Fintype A] [DecidableEq A] [Fintype X]
    (hd2 : 2 ≤ Fintype.card A) (hd6 : Fintype.card A ≤ 6)
    (E : X → Matrix A A ℂ) (hE : IsPOVM E) :
    hmBound E ≤ 2 * (Real.sqrt (robMeas E + 1) - 1) ^ 2 / ((Fintype.card A : ℝ) - 1) ∧
      (¬ IsTrivialPOVM E →
        hmBound E < 2 * (Real.sqrt (robMeas E + 1) - 1) ^ 2 / ((Fintype.card A : ℝ) - 1)) := by sorry

end IncompatRoI
