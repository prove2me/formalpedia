-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5AHessianContinuity.norm_kernelHessian_le_lpNorm_rpow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:46:06.414041+00:00
-- url     : https://prove2.me/submissions/cb719858-da2a-44f6-b546-1ff3134dae4f

import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
import Definitions.hex_1d.hex_a7.Def_V7_Proofs_Stage5AboveTwoLowerS5AHessianContinuity_HessianContinuity
import Theorems.hex_7e.hex_b0.Thm_V7_Stage5AboveTwoLower_S5AHessianContinuity_kernelHessian_zero
import Theorems.hex_55.hex_41.Thm_V7_Stage5AboveTwoLower_S5AHessianContinuity_hessianCoordConstant_nonneg
import Theorems.hex_89.hex_73.Thm_V7_Stage5AboveTwoLower_S5AHessianContinuity_abs_kernelHessianCoord_apply_le
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_cc.hex_16.Thm_O3_lpNorm_nonneg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.kernelHessian_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.pairingCLM_apply



set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AHessianContinuity
open S5ARepair S5AFinalRepair
namespace V7.Stage5AboveTwoLower.S5AHessianContinuity
theorem _root_.solution {r theta : ℝ}
    (hr : 2 < r) (htheta : 1 < theta) (htr : 2 * theta < r) {d : ℕ}
    (x : Point d) :
    ‖kernelHessian r theta x‖ ≤
      hessianCoordConstant r theta d * O3.lpNorm r x ^ (2 * theta - 2) := by
  by_cases hx : x = 0
  · subst x
    rw [kernelHessian_zero hr htheta htr]
    simp [O3.lpNorm_zero (by linarith : 0 < r),
      Real.zero_rpow (by linarith : 2 * theta - 2 ≠ 0)]
  · apply ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (hessianCoordConstant_nonneg hr htheta)
        (Real.rpow_nonneg (O3.lpNorm_nonneg r x) _))
    intro h
    apply (pi_norm_le_iff_of_nonneg
      (mul_nonneg
        (mul_nonneg (hessianCoordConstant_nonneg hr htheta)
          (Real.rpow_nonneg (O3.lpNorm_nonneg r x) _))
        (norm_nonneg h))).2
    intro i
    simpa only [kernelHessian_apply, Real.norm_eq_abs] using
      abs_kernelHessianCoord_apply_le hr htheta x h hx i
end V7.Stage5AboveTwoLower.S5AHessianContinuity
