-- Prove2me | solution 1 for O3.ogmgTerminalDescentCheck_source_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:45:15.764799+00:00
-- url     : https://prove2.me/submissions/c773cbcf-b1cc-49b8-a56f-4251e36a91b2

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
import Theorems.hex_ce.hex_27.Thm_O3_stage9ExecutionConfig_horizon
import Theorems.hex_f6.hex_d3.Thm_O3_stage9ExecutionConfig_theta
import Theorems.hex_47.hex_a0.Thm_O3_ogmgState_zero_current
import Theorems.hex_69.hex_da.Thm_O3_ogmgState_zero_previousV
import Theorems.hex_af.hex_93.Thm_O3_ogmgObservation_point
import Theorems.hex_06.hex_c6.Thm_O3_ogmgObservation_value
import Theorems.hex_69.hex_c2.Thm_O3_ogmgObservation_gradient
import Theorems.hex_bc.hex_d5.Thm_O3_ogmgGradient_eq
import Theorems.hex_20.hex_87.Thm_O3_ogmgState_succ_previousV
import Theorems.hex_78.hex_d5.Thm_O3_ogmgExecutionTrace_length
import Theorems.hex_34.hex_a7.Thm_O3_ogmgFunctionValue_zero
import Theorems.hex_27.hex_fa.Thm_O3_ogmgPairTerm_self
import Theorems.hex_97.hex_ca.Thm_O3_ogmgAllInterpolationChecks_length
import Theorems.hex_ba.hex_f5.Thm_O3_ogmgInterpolationCheck_kind
import Theorems.hex_6a.hex_4c.Thm_O3_ogmgTerminalDescentCheck_holds_iff
import Theorems.hex_88.hex_07.Thm_O3_ogmgTerminal_displacement
import Theorems.hex_fc.hex_10.Thm_O3_pairing_self_eq_lpNorm_two_sq
import Theorems.hex_0f.hex_25.Thm_O3_Stage2RouteC_lpNorm_smul
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_36.hex_3a.Thm_O3_Stage2RouteD_pairing_smul_right
import Theorems.hex_11.hex_46.Thm_O3_euclideanPhaseTrace_length
import Theorems.hex_35.hex_f7.Thm_O3_euclideanTrialTrace_length
import Theorems.hex_96.hex_68.Thm_O3_finiteDataOGMGTrace_length
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_59.hex_28.Thm_O3_stage9Kappa_zero
import Theorems.hex_99.hex_0c.Thm_O3_stage9P_succ
import Theorems.hex_df.hex_17.Thm_O3_stage9P_zero
import Theorems.hex_80.hex_95.Thm_O3_stage9Theta_endpoint
import Theorems.hex_5e.hex_94.Thm_O3_stage9Theta_zero
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.euclideanPhaseTrace_length
attribute [local simp] O3.euclideanTrialTrace_length
attribute [local simp] O3.finiteDataOGMGTrace_length
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] O3.stage9Kappa_zero
attribute [local simp] O3.stage9P_succ
attribute [local simp] O3.stage9P_zero
attribute [local simp] O3.stage9Theta_endpoint
attribute [local simp] O3.stage9Theta_zero


attribute [local simp] O3.stage9ExecutionConfig_horizon
attribute [local simp] O3.stage9ExecutionConfig_theta
attribute [local simp] O3.ogmgState_zero_current
attribute [local simp] O3.ogmgState_zero_previousV
attribute [local simp] O3.ogmgObservation_point
attribute [local simp] O3.ogmgObservation_value
attribute [local simp] O3.ogmgObservation_gradient
attribute [local simp] O3.ogmgGradient_eq
attribute [local simp] O3.ogmgState_succ_previousV
attribute [local simp] O3.ogmgExecutionTrace_length
attribute [local simp] O3.ogmgFunctionValue_zero
attribute [local simp] O3.ogmgPairTerm_self
attribute [local simp] O3.ogmgAllInterpolationChecks_length
attribute [local simp] O3.ogmgInterpolationCheck_kind

set_option autoImplicit true
open scoped BigOperators
open O3
namespace O3
theorem _root_.solution
    (cfg : OGMGExecutionConfig d) (hM : 0 < cfg.M) :
    (ogmgTerminalDescentCheck cfg).Holds ↔
      (ogmgTerminalObservation cfg).value ≤
        (ogmgObservation cfg cfg.horizon).value -
          (lpNorm 2 (ogmgGradient cfg cfg.horizon)) ^ (2 : ℕ) /
            (2 * cfg.M) := by
  rw [ogmgTerminalDescentCheck_holds_iff]
  let g := ogmgGradient cfg cfg.horizon
  let n2 := (lpNorm 2 g) ^ (2 : ℕ)
  have hMne : cfg.M ≠ 0 := ne_of_gt hM
  have hdisp := ogmgTerminal_displacement cfg
  have hpair :
      pairing g
        (ogmgV cfg cfg.horizon - (ogmgState cfg cfg.horizon).current) =
        -cfg.M⁻¹ * n2 := by
    rw [hdisp, Stage2RouteD.pairing_smul_right]
    rw [pairing_self_eq_lpNorm_two_sq]
  have habs : |(-cfg.M⁻¹ : ℝ)| = cfg.M⁻¹ := by
    rw [abs_neg, abs_of_pos (inv_pos.mpr hM)]
  have hnorm :
      (lpNorm 2
        (ogmgV cfg cfg.horizon - (ogmgState cfg cfg.horizon).current)) ^
          (2 : ℕ) = cfg.M⁻¹ ^ (2 : ℕ) * n2 := by
    rw [hdisp, Stage2RouteC.lpNorm_smul (by norm_num), habs]
    dsimp only [n2, g]
    ring
  have hcombine :
      -cfg.M⁻¹ * n2 +
          cfg.M / 2 * (cfg.M⁻¹ ^ (2 : ℕ) * n2) =
        -n2 / (2 * cfg.M) := by
    field_simp [hMne]
    ring
  have hfull :
      (ogmgObservation cfg cfg.horizon).value + (-cfg.M⁻¹ * n2) +
          cfg.M / 2 * (cfg.M⁻¹ ^ (2 : ℕ) * n2) =
        (ogmgObservation cfg cfg.horizon).value -
          (lpNorm 2 (ogmgGradient cfg cfg.horizon)) ^ (2 : ℕ) /
            (2 * cfg.M) := by
    calc
      _ = (ogmgObservation cfg cfg.horizon).value +
          (-cfg.M⁻¹ * n2 +
            cfg.M / 2 * (cfg.M⁻¹ ^ (2 : ℕ) * n2)) := by ring
      _ = (ogmgObservation cfg cfg.horizon).value +
          (-n2 / (2 * cfg.M)) := by rw [hcombine]
      _ = _ := by dsimp only [n2, g]; ring
  rw [hpair, hnorm]
  rw [hfull]
end O3
