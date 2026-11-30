-- Prove2me | solution 1 for V7.Stage1E03.sourcePhaseBReport_shape
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:48:26.464387+00:00
-- url     : https://prove2.me/submissions/a7906fb4-9a2c-4803-9d81-78e459f951f8

import Definitions.hex_44.hex_b1.Def_V7_Proofs_Stage1E03_Refinement
import Definitions.hex_9a.hex_67.Def_V7_Proofs_Stage1E03_Shapes
import Theorems.hex_3b.hex_88.Thm_V7_Stage1E03_phaseATraceFrom_zero
import Theorems.hex_78.hex_aa.Thm_V7_Stage1E03_phaseAGuardsFrom_zero
import Theorems.hex_0a.hex_97.Thm_V7_Stage1E03_phaseATraceFrom_length
import Theorems.hex_a0.hex_7c.Thm_V7_Stage1E03_phaseAGuardsFrom_length
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_04.hex_f3.Thm_O3_euclideanA_succ
import Theorems.hex_e8.hex_19.Thm_O3_euclideanA_zero
import Theorems.hex_c9.hex_ac.Thm_O3_euclideanEstimateState_zero
import Theorems.hex_11.hex_46.Thm_O3_euclideanPhaseTrace_length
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
import Theorems.hex_4f.hex_8e.Thm_V7_Stage1E03_evaluateChecks_error_characterization
import Theorems.hex_e4.hex_04.Thm_V7_Stage1E03_evaluateChecks_error_last
import Theorems.hex_4f.hex_2d.Thm_V7_Stage1E03_evaluateChecks_error_prefix
import Theorems.hex_13.hex_d6.Thm_V7_Stage1E03_evaluateChecks_ok_iff
import Theorems.hex_76.hex_a0.Thm_V7_Stage1E03_ogmgStep_eq_source
import Theorems.hex_ed.hex_e6.Thm_V7_Stage1E03_phaseABudget_eq
import Theorems.hex_2e.hex_cf.Thm_V7_Stage1E03_sourceEstimateState_succ
import Theorems.hex_e7.hex_54.Thm_V7_Stage1E03_sourceEstimateState_zero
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
attribute [local simp] V7.Stage1E03.ogmgStep_eq_source
attribute [local simp] V7.Stage1E03.phaseABudget_eq
attribute [local simp] V7.Stage1E03.sourceEstimateState_succ
attribute [local simp] V7.Stage1E03.sourceEstimateState_zero


attribute [local simp] V7.Stage1E03.phaseATraceFrom_zero
attribute [local simp] V7.Stage1E03.phaseAGuardsFrom_zero
attribute [local simp] V7.Stage1E03.phaseATraceFrom_length
attribute [local simp] V7.Stage1E03.phaseAGuardsFrom_length

set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.shapesPropDecidable
namespace V7.Stage1E03
theorem _root_.solution (inst : PositiveInstance 2 d x0)
    (eps M : ℝ) (n : ℕ) (U : Point d) :
    let cfg := O3.stage9ExecutionConfig n inst.oracle M U
    let newTrace := (List.range n).map fun j =>
      inst.oracle.observe (O3.ogmgState cfg (j + 1)).current
    let checks := allInterpolationChecks n fun i =>
      inst.oracle.observe (O3.ogmgState cfg i).current
    let terminal := terminalCheck
      (inst.oracle.observe (O3.ogmgState cfg n).current)
      (inst.oracle.observe (O3.ogmgV cfg n))
    let report := sourcePhaseBReport inst eps M n U
    (∃ failed, FailureLedger 2 M report failed ∧
      ((failed.kind = .interpolation ∧ report.trace = newTrace ∧
        report.checkedGuards <+: checks) ∨
       (failed.kind = .terminalDescent ∧
        report.trace = newTrace ++ [inst.oracle.observe (O3.ogmgV cfg n)] ∧
        report.checkedGuards = checks ++ [terminal]))) ∨
    (∃ on, report.outcome = .success on ∧
      on = inst.oracle.observe (O3.ogmgState cfg n).current ∧
      report.trace = newTrace ++ [inst.oracle.observe (O3.ogmgV cfg n)] ∧
      report.checkedGuards = checks ++ [terminal] ∧
      (∀ check ∈ report.checkedGuards, CheckHolds 2 M check) ∧
      lpNorm 2 on.gradient ≤ eps) ∨
    (∃ on, report.outcome = .radius on ∧
      on = inst.oracle.observe (O3.ogmgState cfg n).current ∧
      report.trace = newTrace ++ [inst.oracle.observe (O3.ogmgV cfg n)] ∧
      report.checkedGuards = checks ++ [terminal] ∧
      (∀ check ∈ report.checkedGuards, CheckHolds 2 M check) ∧
      eps < lpNorm 2 on.gradient) := by
  dsimp only
  unfold sourcePhaseBReport sourcePhaseBSuffix
  dsimp only
  cases heval : evaluateChecks 2 M
      (allInterpolationChecks n fun i => inst.oracle.observe
        (O3.ogmgState (O3.stage9ExecutionConfig n inst.oracle M U) i).current) with
  | error err =>
      rcases err with ⟨prior, failed⟩
      simp only [heval]
      left
      refine ⟨failed, ?_, Or.inl ?_⟩
      · have hc := evaluateChecks_error_characterization 2 M _ prior failed heval
        exact ⟨rfl, hc.2.1, hc.2.2.1, hc.2.2.2⟩
      · refine ⟨?_, ?_, evaluateChecks_error_prefix 2 M heval⟩
        · have hmem := List.getLast?_eq_some_iff.mp
            (evaluateChecks_error_last 2 M heval)
          rcases hmem with ⟨front, hfront⟩
          have hm : failed ∈ allInterpolationChecks n fun i =>
              inst.oracle.observe (O3.ogmgState
                (O3.stage9ExecutionConfig n inst.oracle M U) i).current := by
            exact List.IsPrefix.mem (by rw [hfront]; simp)
              (evaluateChecks_error_prefix 2 M heval)
          simp only [allInterpolationChecks, List.mem_flatMap, List.mem_map] at hm
          rcases hm with ⟨i, hi, j, hj, rfl⟩
          rfl
        · simp [prependReport]
  | ok passed =>
      have hok := (evaluateChecks_ok_iff 2 M _ passed).1 heval
      obtain ⟨rfl, hall⟩ := hok
      unfold sourceTerminalReport
      dsimp only
      let terminal := terminalCheck
        (inst.oracle.observe (O3.ogmgState
          (O3.stage9ExecutionConfig n inst.oracle M U) n).current)
        (inst.oracle.observe (O3.ogmgV
          (O3.stage9ExecutionConfig n inst.oracle M U) n))
      by_cases ht : CheckHolds 2 M terminal
      · by_cases hs : lpNorm 2 (inst.oracle.observe
            (O3.ogmgState (O3.stage9ExecutionConfig n inst.oracle M U) n).current).gradient ≤ eps
        · right; left
          dsimp only [terminal] at ht ⊢
          simp only [heval, ht, hs, ↓reduceIte]
          refine ⟨_, ?_, rfl, ?_, ?_, ?_, hs⟩
          · simp [prependReport]
          · simp [prependReport, ht, hs]
          · simp [prependReport, ht, hs, terminal]
          · intro check hmem
            simp [prependReport] at hmem
            rcases hmem with hc | hc
            · exact hall check hc
            · subst check
              exact ht
        · right; right
          dsimp only [terminal] at ht ⊢
          simp only [heval, ht, hs, ↓reduceIte]
          refine ⟨_, ?_, rfl, ?_, ?_, ?_, lt_of_not_ge hs⟩
          · simp [prependReport]
          · simp [prependReport, ht, hs]
          · simp [prependReport, ht, hs, terminal]
          · intro check hmem
            simp [prependReport] at hmem
            rcases hmem with hc | hc
            · exact hall check hc
            · subst check
              exact ht
      · left
        dsimp only [terminal] at ht ⊢
        simp only [heval, ht, ↓reduceIte]
        refine ⟨terminal, ?_, Or.inr ?_⟩
        · refine ⟨?_, ?_, ?_, ht⟩
          · simp [prependReport, ht, terminal]
          · simp [prependReport, ht, terminal]
          · intro check hmem
            simp only [prependReport] at hmem
            simp only [List.nil_append] at hmem
            rw [List.dropLast_append_of_ne_nil (by simp :
              [terminalCheck
                (inst.oracle.observe (O3.ogmgState
                  (O3.stage9ExecutionConfig n inst.oracle M U) n).current)
                (inst.oracle.observe (O3.ogmgV
                  (O3.stage9ExecutionConfig n inst.oracle M U) n))] ≠ [])] at hmem
            simp at hmem
            exact hall check hmem
        · refine ⟨rfl, ?_, ?_⟩
          · simp [prependReport, ht, terminal]
          · simp [prependReport, ht, terminal]
end V7.Stage1E03
