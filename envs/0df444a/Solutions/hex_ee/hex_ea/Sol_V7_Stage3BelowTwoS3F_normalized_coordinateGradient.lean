-- Prove2me | solution 1 for V7.Stage3BelowTwoS3F.normalized_coordinateGradient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:16:52.73905+00:00
-- url     : https://prove2.me/submissions/5842506d-a001-401d-84d5-b186108906ba

import Definitions.hex_6e.hex_57.Def_V7_Proofs_Stage3BelowTwoS3F_Ledger
import Definitions.hex_64.hex_1c.Def_V7_Proofs_Stage3BelowTwoS3F_Normalization
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_b9.hex_6c.Thm_O3_Stage2RouteD_pairing_smul_left
import Theorems.hex_36.hex_3a.Thm_O3_Stage2RouteD_pairing_smul_right
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_d1.hex_74.Thm_V7_Stage3BelowTwoS3F_alpha_row
import Theorems.hex_bf.hex_d2.Thm_V7_Stage3BelowTwoS3F_chainChecks_length
import Theorems.hex_96.hex_39.Thm_V7_Stage3BelowTwoS3F_coeffB_zero
import Theorems.hex_c8.hex_5c.Thm_V7_Stage3BelowTwoS3F_coeffC_zero
import Theorems.hex_07.hex_27.Thm_V7_Stage3BelowTwoS3F_dualQ_zero
import Theorems.hex_fc.hex_c6.Thm_V7_Stage3BelowTwoS3F_dualR_zero
import Theorems.hex_46.hex_48.Thm_V7_Stage3BelowTwoS3F_increment_at
import Theorems.hex_4f.hex_73.Thm_V7_Stage3BelowTwoS3F_increment_of_lt
import Theorems.hex_46.hex_4a.Thm_V7_Stage3BelowTwoS3F_phaseTwoObs_zero
import Theorems.hex_85.hex_ec.Thm_V7_Stage3BelowTwoS3F_primalState_zero
import Theorems.hex_9c.hex_86.Thm_V7_Stage3BelowTwoS3F_weight_at
import Theorems.hex_67.hex_34.Thm_V7_Stage3BelowTwoS3F_weight_of_lt
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage3BelowTwoS3F.alpha_row
attribute [local simp] V7.Stage3BelowTwoS3F.chainChecks_length
attribute [local simp] V7.Stage3BelowTwoS3F.coeffB_zero
attribute [local simp] V7.Stage3BelowTwoS3F.coeffC_zero
attribute [local simp] V7.Stage3BelowTwoS3F.dualQ_zero
attribute [local simp] V7.Stage3BelowTwoS3F.dualR_zero
attribute [local simp] V7.Stage3BelowTwoS3F.increment_at
attribute [local simp] V7.Stage3BelowTwoS3F.increment_of_lt
attribute [local simp] V7.Stage3BelowTwoS3F.phaseTwoObs_zero
attribute [local simp] V7.Stage3BelowTwoS3F.primalState_zero
attribute [local simp] V7.Stage3BelowTwoS3F.weight_at
attribute [local simp] V7.Stage3BelowTwoS3F.weight_of_lt



set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F
namespace V7.Stage3BelowTwoS3F
theorem _root_.solution (inst : PositiveInstance p d x0)
    (c : Point d) {M D : ℝ} (hM : 0 < M) (hD : 0 < D) :
    O3.IsCoordinateGradient (normalizedPairOracle c M D inst.oracle).value
      (normalizedPairOracle c M D inst.oracle).gradient := by
  intro y
  have hinner : HasFDerivAt (fun z : Point d => c + D • z)
      (D • ContinuousLinearMap.id ℝ (Point d)) y := by fun_prop
  have hbase := (inst.coordinateGradient (c + D • y)).1.hasFDerivAt
  have hcomp := hbase.comp y hinner
  have hscaled := (hcomp.sub_const (inst.oracle.value c)).const_smul
    (1 / (M * D ^ (2 : ℕ)))
  have hfun : (fun z : Point d =>
      (inst.oracle.value (c + D • z) - inst.oracle.value c) /
        (M * D ^ (2 : ℕ))) =
      (1 / (M * D ^ (2 : ℕ))) •
        (fun z : Point d => inst.oracle.value (c + D • z) - inst.oracle.value c) := by
    funext z
    simp [div_eq_mul_inv, smul_eq_mul, mul_comm]
  constructor
  · dsimp [normalizedPairOracle]
    rw [hfun]
    simpa [Function.comp_apply] using hscaled.differentiableAt
  · intro h
    dsimp [normalizedPairOracle]
    have heq := congrArg (fun T : Point d →L[ℝ] ℝ => T h) hscaled.fderiv
    rw [hfun]
    rw [show fderiv ℝ
      ((1 / (M * D ^ (2 : ℕ))) •
        (fun z : Point d => inst.oracle.value (c + D • z) - inst.oracle.value c)) y h =
      ((1 / (M * D ^ (2 : ℕ))) • fderiv ℝ inst.oracle.value (c + D • y) ∘L
        (D • ContinuousLinearMap.id ℝ (Point d))) h by
          simpa [Function.comp_apply] using heq]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [(inst.coordinateGradient (c + D • y)).2]
    rw [O3.Stage2RouteD.pairing_smul_right,
      O3.Stage2RouteD.pairing_smul_left]
    field_simp [hM.ne', hD.ne']
end V7.Stage3BelowTwoS3F
