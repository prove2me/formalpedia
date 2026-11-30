-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5AGlobalC2.weighted_diagonal_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:47:01.438538+00:00
-- url     : https://prove2.me/submissions/03483f20-6311-4fd6-8e8e-29e3c2ac2686

import Definitions.hex_44.hex_49.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Calculus
import Definitions.hex_4e.hex_0d.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_QuadraticBound
import Theorems.hex_91.hex_f3.Thm_O3_Stage2RouteD_weightedHolder_upper
import Theorems.hex_27.hex_ba.Thm_O3_lpNorm_pos_of_ne_zero
import Theorems.hex_a7.hex_8e.Thm_V7_Stage5AboveTwoLower_S5AHessianContinuity_lpPower_rpow_eq_lpNorm_rpow_of_ne_zero


set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AGlobalC2
open S5ARepair S5AHessianContinuity
namespace V7.Stage5AboveTwoLower.S5AGlobalC2
theorem _root_.solution {r theta : ℝ}
    (hr : 2 < r) {d : ℕ} (x e : Point d) (hx : x ≠ 0) :
    O3.lpPower r x ^ (2 * theta / r - 1) *
        (∑ i, |x i| ^ (r - 2) * e i ^ (2 : ℕ)) ≤
      O3.lpNorm r x ^ (2 * theta - 2) *
        O3.lpNorm r e ^ (2 : ℕ) := by
  have hn : 0 < O3.lpNorm r x := O3.lpNorm_pos_of_ne_zero hx
  have hweighted := O3.Stage2RouteD.weightedHolder_upper hr x e hx
  rw [lpPower_rpow_eq_lpNorm_rpow_of_ne_zero (by linarith : r ≠ 0) x hx]
  have hexp : r * (2 * theta / r - 1) = (2 * theta - 2) + (2 - r) := by
    field_simp [ne_of_gt (by linarith : 0 < r)]
    ring
  rw [hexp, Real.rpow_add hn]
  nlinarith [mul_le_mul_of_nonneg_left hweighted
    (Real.rpow_nonneg hn.le (2 * theta - 2))]
end V7.Stage5AboveTwoLower.S5AGlobalC2
