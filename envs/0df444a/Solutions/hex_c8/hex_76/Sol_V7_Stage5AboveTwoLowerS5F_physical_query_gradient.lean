-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5F.physical_query_gradient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:54:27.241398+00:00
-- url     : https://prove2.me/submissions/afda1390-9ce8-4165-a86a-fb1621a42f9b

import Definitions.hex_74.hex_41.Def_V7_Proofs_Stage5AboveTwoLowerS5F_RateAlgebra
import Definitions.hex_3d.hex_99.Def_V7_Proofs_Stage5AboveTwoLowerS5F_LowerTheorem
import Theorems.hex_0f.hex_25.Thm_O3_Stage2RouteC_lpNorm_smul
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_4f.hex_c1.Thm_O3_one_lt_conjugateExponent
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_3a.hex_81.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairMpd_pos
import Theorems.hex_ea.hex_8e.Thm_V7_Stage5AboveTwoLowerS5F_physicalBackward_forward
import Theorems.hex_c8.hex_3b.Thm_V7_Stage5AboveTwoLowerS5F_prefixState_succ
import Theorems.hex_95.hex_54.Thm_V7_Stage5AboveTwoLowerS5F_prefixState_zero
import Theorems.hex_28.hex_08.Thm_V7_Stage5AboveTwoLowerS5F_unitObjectiveData_assumptions
import Theorems.hex_79.hex_e9.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_assemblePiCLM_apply
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
import Theorems.hex_79.hex_e1.Thm_V7_aboveLowerBaseGradient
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
attribute [local simp] V7.Stage5AboveTwoLowerS5F.prefixState_succ
attribute [local simp] V7.Stage5AboveTwoLowerS5F.prefixState_zero



set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLowerS5A2Envelope
namespace V7.Stage5AboveTwoLowerS5F
theorem _root_.solution {p : ℝ} {d T : ℕ}
    (algorithm : DeterministicExactPairAlgorithm d)
    (hp : 2 < p) (hd : 2 ≤ d) (hT : 1 ≤ T) (hTd : T ≤ d)
    (x0 : Point d) {L R rT : ℝ} (hL : 0 < L) (hR : 0 < R)
    (hrT : 0 < rT) (hrTupper : rT < 4) {t : ℕ} (ht : t < T) :
    let normAlg := normalizedAdversaryAlgorithm x0 L R rT algorithm
    let data := unitObjectiveData p d T normAlg hT hTd
    lpNorm (conjugateExponent p)
        ((physicalOracle x0 L R rT data.completedOracle).gradient
          (physicalForward x0 R rT (data.queries t))) ≥
      L * R / (512 * repairMpd p d * (T : ℝ) ^ (1 + 2 / p)) := by
  dsimp only
  let normAlg := normalizedAdversaryAlgorithm x0 L R rT algorithm
  let data := unitObjectiveData p d T normAlg hT hTd
  have hassum := unitObjectiveData_assumptions normAlg hp hd hT hTd
  have hbar := V7.aboveLowerBaseGradient p hp d T data hassum t ht
  change lpNorm (conjugateExponent p)
      (data.completedOracle.gradient (data.queries t)) ≥
    1 / (128 * repairMpd p d * (T : ℝ) ^ (1 + 2 / p)) at hbar
  let B := L * R / rT
  have hB : 0 < B := by dsimp [B]; positivity
  have hq := O3.one_lt_conjugateExponent (by linarith : 1 < p)
  change lpNorm (conjugateExponent p)
      (B • data.completedOracle.gradient
        (physicalBackward x0 R rT (physicalForward x0 R rT (data.queries t)))) ≥ _
  rw [physicalBackward_forward x0 hR hrT]
  change O3.lpNorm (conjugateExponent p)
      (B • data.completedOracle.gradient (data.queries t)) ≥ _
  rw [O3.Stage2RouteC.lpNorm_smul hq.le, abs_of_pos hB]
  have hden : 0 < repairMpd p d * (T : ℝ) ^ (1 + 2 / p) :=
    mul_pos (repairMpd_pos hp hd) (Real.rpow_pos_of_pos (by positivity) _)
  have hLR : 0 < L * R := mul_pos hL hR
  have hBquarter : L * R / 4 < B := by
    dsimp [B]
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) hrT]
    nlinarith
  have hbarPos : 0 < lpNorm (conjugateExponent p)
      (data.completedOracle.gradient (data.queries t)) := by
    have htarget : 0 < 1 / (128 * repairMpd p d * (T : ℝ) ^ (1 + 2 / p)) := by
      apply one_div_pos.mpr
      exact mul_pos (mul_pos (by norm_num) (repairMpd_pos hp hd))
        (Real.rpow_pos_of_pos (by positivity) _)
    linarith
  apply le_of_lt
  calc
    B * lpNorm (conjugateExponent p)
        (data.completedOracle.gradient (data.queries t)) >
      (L * R / 4) * lpNorm (conjugateExponent p)
        (data.completedOracle.gradient (data.queries t)) :=
      mul_lt_mul_of_pos_right hBquarter hbarPos
    _ ≥ (L * R / 4) *
        (1 / (128 * repairMpd p d * (T : ℝ) ^ (1 + 2 / p))) :=
      mul_le_mul_of_nonneg_left hbar (by positivity)
    _ = L * R / (512 * repairMpd p d * (T : ℝ) ^ (1 + 2 / p)) := by
      field_simp [hden.ne']
      ring
end V7.Stage5AboveTwoLowerS5F
