-- Prove2me | solution 1 for V7.Stage2.dyadic_geometric_sum_le_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:49:15.780363+00:00
-- url     : https://prove2.me/submissions/92da0718-111e-4886-a7ec-e90eb11f15cc

import Definitions.hex_04.hex_99.Def_V7_Proofs_Stage2_GuardSoundness
import Definitions.hex_a6.hex_54.Def_V7_Proofs_Stage2_Geometric
import Theorems.hex_d8.hex_0a.Thm_V7_Stage2_two_rpow_gt_one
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
import Theorems.hex_f0.hex_2c.Thm_V7_Stage1E03_legacyInstance_L
import Theorems.hex_c9.hex_b2.Thm_V7_Stage1E03_legacyInstance_eps
import Theorems.hex_47.hex_1a.Thm_V7_Stage1E03_legacyInstance_f
import Theorems.hex_97.hex_e6.Thm_V7_Stage1E03_legacyInstance_grad
import Theorems.hex_60.hex_bd.Thm_V7_Stage1E03_legacyInstance_oracle
import Theorems.hex_3f.hex_21.Thm_V7_Stage1E03_legacyInstance_radius
import Theorems.hex_a0.hex_28.Thm_V7_Stage1E03_legacyInstance_x0
import Theorems.hex_76.hex_a0.Thm_V7_Stage1E03_ogmgStep_eq_source
import Theorems.hex_ed.hex_e6.Thm_V7_Stage1E03_phaseABudget_eq
import Theorems.hex_a0.hex_7c.Thm_V7_Stage1E03_phaseAGuardsFrom_length
import Theorems.hex_78.hex_aa.Thm_V7_Stage1E03_phaseAGuardsFrom_zero
import Theorems.hex_0a.hex_97.Thm_V7_Stage1E03_phaseATraceFrom_length
import Theorems.hex_3b.hex_88.Thm_V7_Stage1E03_phaseATraceFrom_zero
import Theorems.hex_df.hex_77.Thm_V7_Stage1E03_sourceEstimateState_eq_legacy
import Theorems.hex_2e.hex_cf.Thm_V7_Stage1E03_sourceEstimateState_succ
import Theorems.hex_e7.hex_54.Thm_V7_Stage1E03_sourceEstimateState_zero
import Theorems.hex_42.hex_a1.Thm_V7_Stage1E03_sourceNewTrace_length
import Theorems.hex_a1.hex_c1.Thm_V7_Stage1E03_sourcePlannedTrace_length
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


section
set_option autoImplicit true
namespace V7
namespace Stage2
open scoped BigOperators
private theorem finite_geometric_sum_le {c ratio : ℝ}
    (hc : 0 ≤ c) (hratio : 1 < ratio) (N : ℕ) :
    ∑ n ∈ Finset.range N, c * ratio ^ n ≤
      c * ratio ^ N / (ratio - 1) := by
  rw [← Finset.mul_sum, geom_sum_eq hratio.ne']
  have hden : 0 < ratio - 1 := sub_pos.mpr hratio
  have hpow : 0 ≤ ratio ^ N := pow_nonneg (by linarith) _
  calc
    c * ((ratio ^ N - 1) / (ratio - 1)) =
        c * (ratio ^ N - 1) / (ratio - 1) := by ring
    _ ≤ c * ratio ^ N / (ratio - 1) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hc) hden.le
private theorem geometric_coefficient_eq {a : ℝ} (ha : 0 < a) :
    (2 : ℝ) ^ a / ((2 : ℝ) ^ a - 1) =
      1 / (1 - (2 : ℝ) ^ (-a)) := by
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have hr : (2 : ℝ) ^ a ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  field_simp
end Stage2
end V7
end

set_option autoImplicit true
open V7
open V7.Stage2
open scoped BigOperators
namespace V7.Stage2
theorem _root_.solution {a beta : ℝ}
    (ha : 0 < a) (hbeta : 0 ≤ beta) (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ j * beta) ^ a ≤
      (((2 : ℝ) ^ J * beta) ^ a) / (1 - (2 : ℝ) ^ (-a)) := by
  by_cases hb : beta = 0
  · subst beta
    simp [Real.zero_rpow ha.ne']
  have hbetaPos : 0 < beta := lt_of_le_of_ne hbeta (Ne.symm hb)
  have hratio : 1 < (2 : ℝ) ^ a := two_rpow_gt_one ha
  have hbetaPow : 0 ≤ beta ^ a := Real.rpow_nonneg hbeta _
  have hrewrite :
      ∑ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ j * beta) ^ a =
        ∑ j ∈ Finset.range (J + 1), beta ^ a * ((2 : ℝ) ^ a) ^ j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Real.mul_rpow (pow_nonneg (by norm_num) _) hbeta]
    rw [Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2) a j]
    ring
  rw [hrewrite]
  have hgeom := finite_geometric_sum_le hbetaPow hratio (J + 1)
  have hend : (((2 : ℝ) ^ J * beta) ^ a) =
      beta ^ a * ((2 : ℝ) ^ a) ^ J := by
    rw [Real.mul_rpow (pow_nonneg (by norm_num) _) hbeta]
    rw [Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2) a J]
    ring
  rw [hend]
  calc
    ∑ j ∈ Finset.range (J + 1), beta ^ a * ((2 : ℝ) ^ a) ^ j
        ≤ beta ^ a * ((2 : ℝ) ^ a) ^ (J + 1) /
            ((2 : ℝ) ^ a - 1) := hgeom
    _ = (2 : ℝ) ^ a / ((2 : ℝ) ^ a - 1) *
          (beta ^ a * ((2 : ℝ) ^ a) ^ J) := by rw [pow_succ]; ring
    _ = (beta ^ a * ((2 : ℝ) ^ a) ^ J) /
          (1 - (2 : ℝ) ^ (-a)) := by
      rw [geometric_coefficient_eq ha]
      ring
end V7.Stage2
