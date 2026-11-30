-- Prove2me | solution 1 for SoberonConvexBody.Tensors.obstruction_ne_zero_near_standard
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:36:31.610498+00:00
-- url     : https://prove2.me/submissions/0c3c8f00-8729-4404-9dae-7cafe156a51b

import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
import Theorems.hex_a2.hex_ca.Thm_SoberonConvexBody_Tensors_coordinateVector_apply
import Theorems.hex_ca.hex_2f.Thm_SoberonConvexBody_Tensors_four_term_sq_le
import Theorems.hex_fc.hex_ff.Thm_SoberonConvexBody_Tensors_abs_mixed_term_le
import Theorems.hex_88.hex_df.Thm_SoberonConvexBody_Tensors_tensor_zero_cubic_residual
import Theorems.hex_1a.hex_87.Thm_SoberonConvexBody_Tensors_tensor_zero_coordinate_sum
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
attribute [local simp] SoberonConvexBody.Tensors.A_zero


attribute [local simp] SoberonConvexBody.Tensors.coordinateVector_apply

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set
namespace SoberonConvexBody.Tensors
theorem _root_.solution (tau : Real) (q : Fin 4 -> E4)
    (ht : 0 < tau) (ht' : tau < 1 / 4)
    (hq : q ∈ tensorIdentityNeighborhood) : obstruction tau q ≠ 0 := by
  intro hz
  rcases hq with ⟨hD, hb1, hb2, hb3, hv1, hv2, hv3, hw⟩
  let x := q 1 0
  let y := q 2 0
  let z := q 3 0
  let R := x^2 + y^2 + z^2
  let s := x + y + z
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hs := tensor_zero_coordinate_sum tau q hz
  have hQ := tensor_zero_cubic_residual tau q hz
  have hm1 := abs_mixed_term_le (localB q 1 - 1) y z (1/16) (by norm_num) hb1.le
  have hm2 := abs_mixed_term_le (localB q 2 - 1) x z (1/16) (by norm_num) hb2.le
  have hm3 := abs_mixed_term_le (localB q 3 - 1) x y (1/16) (by norm_num) hb3.le
  have hErr : 2 * ((localB q 1 - 1) * y * z +
      (localB q 2 - 1) * x * z + (localB q 3 - 1) * x * y) ≤ R / 8 := by
    dsimp [R]
    linarith [le_abs_self ((localB q 1 - 1) * y * z),
      le_abs_self ((localB q 2 - 1) * x * z),
      le_abs_self ((localB q 3 - 1) * x * y)]
  have hV1 := mul_le_mul_of_nonneg_right hv1.le (sq_nonneg x)
  have hV2 := mul_le_mul_of_nonneg_right hv2.le (sq_nonneg y)
  have hV3 := mul_le_mul_of_nonneg_right hv3.le (sq_nonneg z)
  have hW := mul_le_mul_of_nonneg_right hw.le (sq_nonneg tau)
  have hC := four_term_sq_le (localV1 q * x) (localV2 q * y)
    (localV3 q * z) (-tau * localW q)
  have hsBound : s^2 ≤ R / 16 + 4 * tau^2 := by
    change s = localV1 q * x + localV2 q * y + localV3 q * z -
      tau * localW q at hs
    rw [hs]
    dsimp [R]
    nlinarith only [hC, hV1, hV2, hV3, hW]
  have hIdentity : R + 3 * tau * localD q = s^2 +
      2 * ((localB q 1 - 1) * y * z +
        (localB q 2 - 1) * x * z + (localB q 3 - 1) * x * y) := by
    dsimp [R, s, x, y, z]
    linear_combination hQ
  have hDt : (3 / 2 : Real) * tau < 3 * tau * localD q := by
    nlinarith only [mul_pos ht (sub_pos.mpr hD)]
  have htSq : 4 * tau^2 < tau := by
    nlinarith only [mul_pos ht (sub_pos.mpr ht')]
  linarith only [ht, hR, hErr, hsBound, hIdentity, hDt, htSq]
end SoberonConvexBody.Tensors
