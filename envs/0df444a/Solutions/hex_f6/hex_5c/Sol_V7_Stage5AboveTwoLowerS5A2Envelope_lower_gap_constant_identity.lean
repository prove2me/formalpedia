-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.lower_gap_constant_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:09:48.79877+00:00
-- url     : https://prove2.me/submissions/1af2d6a6-237d-4962-928c-ae9d32aa0a9d

import Definitions.hex_74.hex_c0.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ExactPairCompletion
import Definitions.hex_e0.hex_23.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_QueryGap
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_79.hex_e9.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_assemblePiCLM_apply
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
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLowerResume
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p Delta chi delta beta M : ℝ} {T : ℕ}
    (hp : 0 < p) (hT : 1 ≤ T) (hM : 0 < M)
    (hDelta : Delta = (T : ℝ) ^ (-1 / p))
    (hdelta : delta = Delta / (2 * T))
    (hchi : chi = delta / 2) (hbeta : beta = chi / M) :
    beta * Delta / 4 =
      1 / (16 * M * (T : ℝ) ^ (1 + 2 / p)) := by
  have hTreal : 0 < (T : ℝ) := by exact_mod_cast hT
  have hpow : ((T : ℝ) ^ (-1 / p)) ^ (2 : ℕ) =
      (T : ℝ) ^ (-2 / p) := by
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul hTreal.le]
    congr 1
    ring
  have hcombine : (T : ℝ) ^ (-2 / p) *
      (T : ℝ) ^ (1 + 2 / p) = (T : ℝ) := by
    rw [← Real.rpow_add hTreal]
    convert Real.rpow_one (T : ℝ) using 2 <;> ring
  have hcore : ((T : ℝ) ^ (-1 / p)) ^ (2 : ℕ) *
      (T : ℝ) ^ (1 + 2 / p) = (T : ℝ) := by
    rw [hpow]
    exact hcombine
  rw [hbeta, hchi, hdelta, hDelta]
  rw [div_div]
  field_simp [hM.ne', hTreal.ne', (Real.rpow_pos_of_pos hTreal _).ne']
  ring_nf at hcore ⊢
  simp [hp.ne'] at hcore ⊢
  nlinarith
end V7.Stage5AboveTwoLowerS5A2Envelope
