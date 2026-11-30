-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.lowerKernelPhi_convex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:31:40.661923+00:00
-- url     : https://prove2.me/submissions/fb0fe330-aeec-4392-8c1f-2a0fa849326a

import Definitions.hex_60.hex_d2.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_PrimalOptimality
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Definitions.hex_f9.hex_df.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelConvexity
import Theorems.hex_d3.hex_f5.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_convexOn_lpNorm
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_cc.hex_16.Thm_O3_lpNorm_nonneg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_79.hex_e9.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_assemblePiCLM_apply
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
import Theorems.hex_ae.hex_18.Thm_V7_Stage5AboveTwoLower_lowerKernelPhi_eq_norm_power
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage5AboveTwoLower.S5AGlobalC2.assemblePiCLM_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.kernelHessian_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.pairingCLM_apply



set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {r theta : ℝ}
    (hr : 1 ≤ r) (htheta : 1 < theta) {d : ℕ} :
    O3.IsConvexObjective (lowerKernelPhi (d := d) r theta) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hnorm := (convexOn_lpNorm (d := d) hr).2
    (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hcomboNonneg : 0 ≤ a * lpNorm r x + b * lpNorm r y :=
    add_nonneg (mul_nonneg ha (O3.lpNorm_nonneg r x))
      (mul_nonneg hb (O3.lpNorm_nonneg r y))
  have hmono : lpNorm r (a • x + b • y) ^ (2 * theta) ≤
      (a * lpNorm r x + b * lpNorm r y) ^ (2 * theta) :=
    Real.rpow_le_rpow (O3.lpNorm_nonneg r _) hnorm (by linarith)
  have hpow := (convexOn_rpow (by linarith : 1 ≤ 2 * theta)).2
    (show lpNorm r x ∈ Set.Ici (0 : ℝ) from O3.lpNorm_nonneg r x)
    (show lpNorm r y ∈ Set.Ici (0 : ℝ) from O3.lpNorm_nonneg r y)
    ha hb hab
  have hpow' : (a * lpNorm r x + b * lpNorm r y) ^ (2 * theta) ≤
      a * lpNorm r x ^ (2 * theta) +
        b * lpNorm r y ^ (2 * theta) := by
    simpa [smul_eq_mul] using hpow
  rw [lowerKernelPhi_eq_norm_power (by linarith : r ≠ 0),
    lowerKernelPhi_eq_norm_power (by linarith : r ≠ 0),
    lowerKernelPhi_eq_norm_power (by linarith : r ≠ 0)]
  change 2 * lpNorm r (a • x + b • y) ^ (2 * theta) ≤
    a * (2 * lpNorm r x ^ (2 * theta)) +
      b * (2 * lpNorm r y ^ (2 * theta))
  nlinarith
end V7.Stage5AboveTwoLowerS5A2Envelope
