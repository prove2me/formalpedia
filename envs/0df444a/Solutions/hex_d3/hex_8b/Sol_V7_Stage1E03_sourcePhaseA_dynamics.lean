-- Prove2me | solution 1 for V7.Stage1E03.sourcePhaseA_dynamics
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:47:34.768624+00:00
-- url     : https://prove2.me/submissions/a2e7970c-a421-4e91-8bc9-704693415f86

import Definitions.hex_bb.hex_7f.Def_V7_Proofs_Stage1E03_Ledger
import Definitions.hex_37.hex_8a.Def_V7_Proofs_Stage1E03_SourceData
import Theorems.hex_e7.hex_54.Thm_V7_Stage1E03_sourceEstimateState_zero
import Theorems.hex_2e.hex_cf.Thm_V7_Stage1E03_sourceEstimateState_succ
import Theorems.hex_fe.hex_15.Thm_V7_Stage1E03_sourceEstimate_cumulative
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_34.hex_db.Thm_O3_euclideanA_increment_pos
import Theorems.hex_1f.hex_70.Thm_O3_euclideanA_nonneg
import Theorems.hex_89.hex_75.Thm_O3_euclideanA_pos_of_one_le
import Theorems.hex_04.hex_f3.Thm_O3_euclideanA_succ
import Theorems.hex_e8.hex_19.Thm_O3_euclideanA_zero
import Theorems.hex_c9.hex_ac.Thm_O3_euclideanEstimateState_zero
import Theorems.hex_11.hex_46.Thm_O3_euclideanPhaseTrace_length
import Theorems.hex_35.hex_f7.Thm_O3_euclideanTrialTrace_length
import Theorems.hex_47.hex_4f.Thm_O3_euclideanWeight_equation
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


attribute [local simp] V7.Stage1E03.sourceEstimateState_zero
attribute [local simp] V7.Stage1E03.sourceEstimateState_succ

set_option autoImplicit true
open scoped BigOperators
open V7
open V7.Stage1E03
namespace V7.Stage1E03
theorem _root_.solution (inst : PositiveInstance 2 d x0)
    (M D : ℝ) (m : ℕ) (hM : 0 < M) :
    EuclideanGapDynamics (sourcePhaseAData inst M D m) := by
  refine ⟨hM, rfl, rfl, ?_, ?_⟩
  · simp [sourcePhaseAData, sourceEstimateMinimizer,
      O3.Stage8EuclideanMinimizer.euclideanPsiMinimizer]
  intro k hk
  have ha : 0 < O3.euclideanWeight (O3.euclideanA k) :=
    O3.euclideanA_increment_pos k
  have hApos : 0 < O3.euclideanA (k + 1) :=
    O3.euclideanA_pos_of_one_le (by omega)
  have hden : 0 < O3.euclideanA k + O3.euclideanWeight (O3.euclideanA k) :=
    add_pos_of_nonneg_of_pos (O3.euclideanA_nonneg k) ha
  refine ⟨ha, ?_, rfl, ?_, ?_, ?_⟩
  · change (O3.euclideanWeight (O3.euclideanA k)) ^ (2 : ℕ) =
      O3.euclideanA k + O3.euclideanWeight (O3.euclideanA k)
    exact O3.euclideanWeight_equation (O3.euclideanA_nonneg k)
  · change estimateQuery M x0 k (sourceEstimateState inst.oracle M x0 k) =
      (O3.euclideanA k /
          (O3.euclideanA k + O3.euclideanWeight (O3.euclideanA k))) •
        (sourceEstimateState inst.oracle M x0 k).accelerated +
      (O3.euclideanWeight (O3.euclideanA k) /
          (O3.euclideanA k + O3.euclideanWeight (O3.euclideanA k))) •
        sourceEstimateMinimizer inst.oracle M x0 k
    unfold estimateQuery sourceEstimateMinimizer
    funext j
    simp only [O3.euclideanBarycenter, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    field_simp [hden.ne']
  · change sourceEstimateMinimizer inst.oracle M x0 (k + 1) =
      x0 - (1 / M) •
        (fun j => ∑ i ∈ Finset.range (k + 1),
          O3.euclideanWeight (O3.euclideanA i) *
            inst.oracle.gradient (estimateQuery M x0 i
              (sourceEstimateState inst.oracle M x0 i)) j)
    unfold sourceEstimateMinimizer
    rw [sourceEstimate_cumulative]
    rw [one_div]
    rfl
  · change (sourceEstimateState inst.oracle M x0 (k + 1)).accelerated =
      (O3.euclideanA k /
          (O3.euclideanA k + O3.euclideanWeight (O3.euclideanA k))) •
        (sourceEstimateState inst.oracle M x0 k).accelerated +
      (O3.euclideanWeight (O3.euclideanA k) /
          (O3.euclideanA k + O3.euclideanWeight (O3.euclideanA k))) •
        sourceEstimateMinimizer inst.oracle M x0 (k + 1)
    simp only [sourceEstimateMinimizer, sourceEstimateState_succ,
      nextEstimateState]
    unfold O3.euclideanBarycenter
    funext j
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    field_simp [hden.ne']
end V7.Stage1E03
