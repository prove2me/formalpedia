-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5AHessianContinuity.hessianAmbientConstant_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:14:06.585852+00:00
-- url     : https://prove2.me/submissions/b9b96d91-65b9-46fb-9660-728a6b883428

import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
import Definitions.hex_1d.hex_a7.Def_V7_Proofs_Stage5AboveTwoLowerS5AHessianContinuity_HessianContinuity
import Theorems.hex_55.hex_41.Thm_V7_Stage5AboveTwoLower_S5AHessianContinuity_hessianCoordConstant_nonneg
import Theorems.hex_ed.hex_2e.Thm_V7_Stage5AboveTwoLower_S5AFinalRepair_lpAmbientConstant_nonneg


set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AHessianContinuity
open S5ARepair S5AFinalRepair
namespace V7.Stage5AboveTwoLower.S5AHessianContinuity
theorem _root_.solution {r theta : ℝ}
    (hr : 2 < r) (htheta : 1 < theta) {d : ℕ} :
    0 ≤ hessianAmbientConstant r theta d := by
  unfold hessianAmbientConstant
  exact mul_nonneg (hessianCoordConstant_nonneg hr htheta)
    (Real.rpow_nonneg (lpAmbientConstant_nonneg r d) _)
end V7.Stage5AboveTwoLower.S5AHessianContinuity
