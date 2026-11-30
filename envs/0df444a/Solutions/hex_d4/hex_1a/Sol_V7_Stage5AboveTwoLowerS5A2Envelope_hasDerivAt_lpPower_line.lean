-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.hasDerivAt_lpPower_line
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:49:31.154787+00:00
-- url     : https://prove2.me/submissions/aaa70196-f33e-4499-afe6-5c0e9b249ebc

import Definitions.hex_95.hex_a1.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryLinearization
import Definitions.hex_38.hex_92.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryClassification
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_79.hex_e9.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_assemblePiCLM_apply
import Theorems.hex_65.hex_5c.Thm_V7_Stage5AboveTwoLower_S5ARepair_hasFDerivAt_lpPower
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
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
open scoped BigOperators
open Stage5AboveTwoLower.S5ARepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p : ℝ} (hp : 2 < p)
    (x h : Point d) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ O3.lpPower p (x + s • h))
      (p * O3.Stage2RouteA.linePowerPair p x h t) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • h) h t := by
    simpa using ((hasDerivAt_id t).smul_const h).const_add x
  have hc := (hasFDerivAt_lpPower (by linarith : 1 < p) (x + t • h)).comp
    t hline.hasFDerivAt
  simpa [lpPowerFDeriv, pairingCLM_apply,
    O3.Stage2RouteA.linePowerPair, Function.comp_def] using hc.hasDerivAt
end V7.Stage5AboveTwoLowerS5A2Envelope
