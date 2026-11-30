-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5ARepair.hasDerivAt_kernelLine_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:13:35.302565+00:00
-- url     : https://prove2.me/submissions/7f449ae8-2a43-4689-bd50-d866130e8ae1

import Definitions.hex_ff.hex_30.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_Parameters
import Definitions.hex_17.hex_fe.Def_V7_Proofs_Stage5AboveTwoLower_KernelElementary
import Definitions.hex_63.hex_07.Def_O3_Stage2RouteA
import Definitions.hex_9d.hex_ca.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelLineCalculus
import Theorems.hex_02.hex_e0.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelLine_eq_radial_of_eq_zero
import Theorems.hex_2f.hex_07.Thm_O3_Stage2RouteA_hasDerivAt_abs_affine_rpow
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5ARepair
open O3.Stage2RouteA
namespace V7.Stage5AboveTwoLower.S5ARepair
theorem _root_.solution {r theta : ℝ}
    (hr : 1 ≤ r) (htheta : 1 < theta)
    (x h : Point d) (t : ℝ) (hz : x + t • h = 0) :
    HasDerivAt (kernelLine r theta x h) 0 t := by
  rw [kernelLine_eq_radial_of_eq_zero hr x h t hz]
  have habs := O3.Stage2RouteA.hasDerivAt_abs_affine_rpow
    (p := 2 * theta) (a := -t) (b := 1) (t := t)
    (by nlinarith : 1 < 2 * theta)
  simp only [mul_one, neg_add_cancel, abs_zero, mul_zero] at habs
  have hfun : (fun s : ℝ ↦ |-t + s| ^ (2 * theta)) =
      fun s : ℝ ↦ |s - t| ^ (2 * theta) := by
    funext s
    congr 2
    ring
  rw [hfun] at habs
  simpa only [mul_assoc, mul_zero] using
    habs.const_mul (2 * (lpNorm r h) ^ (2 * theta))
end V7.Stage5AboveTwoLower.S5ARepair
