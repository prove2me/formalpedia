-- Prove2me | solution 1 for V7.euclideanTrial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:59:13.515639+00:00
-- url     : https://prove2.me/submissions/b0b963c3-af5a-4159-b1b9-7bf7e2760099

import Definitions.hex_af.hex_db.Def_V7_Proofs_Stage1E03_Certificate
import Definitions.hex_43.hex_d5.Def_V7_Proofs_Stage1E03_Proof
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_04.hex_f3.Thm_O3_euclideanA_succ
import Theorems.hex_e8.hex_19.Thm_O3_euclideanA_zero
import Theorems.hex_c9.hex_ac.Thm_O3_euclideanEstimateState_zero
import Theorems.hex_11.hex_46.Thm_O3_euclideanPhaseTrace_length
import Theorems.hex_08.hex_2d.Thm_O3_euclideanTrialCallBudget_horizon
import Theorems.hex_35.hex_f7.Thm_O3_euclideanTrialTrace_length
import Theorems.hex_96.hex_68.Thm_O3_finiteDataOGMGTrace_length
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_97.hex_ca.Thm_O3_ogmgAllInterpolationChecks_length
import Theorems.hex_78.hex_d5.Thm_O3_ogmgExecutionTrace_length
import Theorems.hex_34.hex_a7.Thm_O3_ogmgFunctionValue_zero
import Theorems.hex_bc.hex_d5.Thm_O3_ogmgGradient_eq
import Theorems.hex_ba.hex_f5.Thm_O3_ogmgInterpolationCheck_kind
import Theorems.hex_69.hex_c2.Thm_O3_ogmgObservation_gradient
import Theorems.hex_af.hex_93.Thm_O3_ogmgObservation_point
import Theorems.hex_06.hex_c6.Thm_O3_ogmgObservation_value
import Theorems.hex_27.hex_fa.Thm_O3_ogmgPairTerm_self
import Theorems.hex_20.hex_87.Thm_O3_ogmgState_succ_previousV
import Theorems.hex_47.hex_a0.Thm_O3_ogmgState_zero_current
import Theorems.hex_69.hex_da.Thm_O3_ogmgState_zero_previousV
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_ce.hex_27.Thm_O3_stage9ExecutionConfig_horizon
import Theorems.hex_f6.hex_d3.Thm_O3_stage9ExecutionConfig_theta
import Theorems.hex_59.hex_28.Thm_O3_stage9Kappa_zero
import Theorems.hex_99.hex_0c.Thm_O3_stage9P_succ
import Theorems.hex_df.hex_17.Thm_O3_stage9P_zero
import Theorems.hex_80.hex_95.Thm_O3_stage9Theta_endpoint
import Theorems.hex_5e.hex_94.Thm_O3_stage9Theta_zero
import Theorems.hex_b4.hex_ad.Thm_V7_Stage1E03_eval_full_eq_source
import Theorems.hex_af.hex_05.Thm_V7_Stage1E03_fullShape_calls_le
import Theorems.hex_f0.hex_2c.Thm_V7_Stage1E03_legacyInstance_L
import Theorems.hex_c9.hex_b2.Thm_V7_Stage1E03_legacyInstance_eps
import Theorems.hex_47.hex_1a.Thm_V7_Stage1E03_legacyInstance_f
import Theorems.hex_97.hex_e6.Thm_V7_Stage1E03_legacyInstance_grad
import Theorems.hex_60.hex_bd.Thm_V7_Stage1E03_legacyInstance_oracle
import Theorems.hex_3f.hex_21.Thm_V7_Stage1E03_legacyInstance_radius
import Theorems.hex_a0.hex_28.Thm_V7_Stage1E03_legacyInstance_x0
import Theorems.hex_76.hex_a0.Thm_V7_Stage1E03_ogmgStep_eq_source
import Theorems.hex_3b.hex_0d.Thm_V7_Stage1E03_one_le_horizon
import Theorems.hex_ed.hex_e6.Thm_V7_Stage1E03_phaseABudget_eq
import Theorems.hex_a0.hex_7c.Thm_V7_Stage1E03_phaseAGuardsFrom_length
import Theorems.hex_78.hex_aa.Thm_V7_Stage1E03_phaseAGuardsFrom_zero
import Theorems.hex_0a.hex_97.Thm_V7_Stage1E03_phaseATraceFrom_length
import Theorems.hex_3b.hex_88.Thm_V7_Stage1E03_phaseATraceFrom_zero
import Theorems.hex_a2.hex_41.Thm_V7_Stage1E03_programTrial_executes
import Theorems.hex_df.hex_77.Thm_V7_Stage1E03_sourceEstimateState_eq_legacy
import Theorems.hex_2e.hex_cf.Thm_V7_Stage1E03_sourceEstimateState_succ
import Theorems.hex_e7.hex_54.Thm_V7_Stage1E03_sourceEstimateState_zero
import Theorems.hex_fd.hex_0b.Thm_V7_Stage1E03_sourceFullReport_shape
import Theorems.hex_42.hex_a1.Thm_V7_Stage1E03_sourceNewTrace_length
import Theorems.hex_a1.hex_c1.Thm_V7_Stage1E03_sourcePlannedTrace_length
import Theorems.hex_a3.hex_5c.Thm_V7_Stage1E03_source_operational_contract
import Theorems.hex_6a.hex_a1.Thm_V7_Stage1E03_source_trial_certificate
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.euclideanA_succ
attribute [local simp] O3.euclideanA_zero
attribute [local simp] O3.euclideanEstimateState_zero
attribute [local simp] O3.euclideanPhaseTrace_length
attribute [local simp] O3.euclideanTrialTrace_length
attribute [local simp] O3.finiteDataOGMGTrace_length
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.ogmgAllInterpolationChecks_length
attribute [local simp] O3.ogmgExecutionTrace_length
attribute [local simp] O3.ogmgFunctionValue_zero
attribute [local simp] O3.ogmgGradient_eq
attribute [local simp] O3.ogmgInterpolationCheck_kind
attribute [local simp] O3.ogmgObservation_gradient
attribute [local simp] O3.ogmgObservation_point
attribute [local simp] O3.ogmgObservation_value
attribute [local simp] O3.ogmgPairTerm_self
attribute [local simp] O3.ogmgState_succ_previousV
attribute [local simp] O3.ogmgState_zero_current
attribute [local simp] O3.ogmgState_zero_previousV
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] O3.stage9ExecutionConfig_horizon
attribute [local simp] O3.stage9ExecutionConfig_theta
attribute [local simp] O3.stage9Kappa_zero
attribute [local simp] O3.stage9P_succ
attribute [local simp] O3.stage9P_zero
attribute [local simp] O3.stage9Theta_endpoint
attribute [local simp] O3.stage9Theta_zero
attribute [local simp] V7.Stage1E03.legacyInstance_L
attribute [local simp] V7.Stage1E03.legacyInstance_eps
attribute [local simp] V7.Stage1E03.legacyInstance_f
attribute [local simp] V7.Stage1E03.legacyInstance_grad
attribute [local simp] V7.Stage1E03.legacyInstance_oracle
attribute [local simp] V7.Stage1E03.legacyInstance_radius
attribute [local simp] V7.Stage1E03.legacyInstance_x0
attribute [local simp] V7.Stage1E03.ogmgStep_eq_source
attribute [local simp] V7.Stage1E03.phaseABudget_eq
attribute [local simp] V7.Stage1E03.phaseAGuardsFrom_length
attribute [local simp] V7.Stage1E03.phaseAGuardsFrom_zero
attribute [local simp] V7.Stage1E03.phaseATraceFrom_length
attribute [local simp] V7.Stage1E03.phaseATraceFrom_zero
attribute [local simp] V7.Stage1E03.sourceEstimateState_eq_legacy
attribute [local simp] V7.Stage1E03.sourceEstimateState_succ
attribute [local simp] V7.Stage1E03.sourceEstimateState_zero
attribute [local simp] V7.Stage1E03.sourceNewTrace_length
attribute [local simp] V7.Stage1E03.sourcePlannedTrace_length



set_option autoImplicit true
open V7
open Stage1E03
namespace V7
theorem _root_.solution : EuclideanTrialStatement := by
  refine ⟨10, by norm_num, ?_⟩
  intro d eps M D heps hM hD x0 cached
  let n := horizon eps M D
  let trial := euclideanLocalTrial eps x0 n
  refine ⟨n, n, trial, ?_, rfl, ?_⟩
  · rfl
  intro inst hcached hG hDG
  have hMD : eps < M * D := by
    have hmul := mul_le_mul_of_nonneg_left hDG hM.le
    have hcancel : M * (lpNorm 2 (inst.oracle.gradient x0) / M) =
        lpNorm 2 (inst.oracle.gradient x0) := by field_simp [hM.ne']
    rw [hcancel] at hmul
    linarith
  have hkappa : 1 < M * D / eps := by
    exact (lt_div_iff₀ heps).2 (by simpa using hMD)
  have hn : 1 ≤ n := by
    simpa [n] using one_le_horizon hkappa.le
  let report := sourcePhaseAReport inst eps M n 0 n
  let phaseA := sourcePhaseAData inst M D n
  let phaseB := sourcePhaseBData inst M n (sourceU inst M n)
  have hshape : FullReportShape inst eps M n report := by
    simpa [report] using sourceFullReport_shape inst eps M n hn
  refine ⟨report, phaseA, phaseB, ?_, ?_, ?_, ?_, ?_⟩
  · change (programTrial fun M _D _cached =>
        ⟨phaseABudget n n,
          phaseAProgram eps M x0 n 0 ⟨x0, 0⟩ none [] n⟩).Executes
        M D cached inst.oracle report
    have hexec := programTrial_executes inst.oracle (fun M _D _cached =>
      ⟨phaseABudget n n,
        phaseAProgram eps M x0 n 0 ⟨x0, 0⟩ none [] n⟩) M D cached
    rw [eval_full_eq_source inst eps M n (by omega)] at hexec
    simpa [report] using hexec
  · exact source_trial_certificate inst eps M D n heps hM hD hn rfl
      hkappa.le hG cached hcached report hshape
  · simpa [phaseA, phaseB] using
      source_operational_contract inst eps M D n hM hn report hshape
  · simpa using fullShape_calls_le hshape
  · have hcallsNat := fullShape_calls_le hshape
    have hcallsReal : (report.calls : ℝ) ≤
        (O3.euclideanTrialCallBudget n n : ℝ) := by
      exact_mod_cast hcallsNat
    have hbudget := O3.euclideanTrialCallBudget_horizon (kappa := M * D / eps)
      hkappa.le
    exact hcallsReal.trans (by
      simpa [n, horizon, O3.euclideanHorizon] using hbudget)
end V7
