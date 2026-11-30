-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.finite_horizon_expected_joinedTrajectoryCost_le_nine
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:34:58.107472+00:00
-- url     : https://prove2.me/submissions/0b2e2a9e-962d-47a9-a58d-2435ee6cd1c0

import Definitions.hex_42.hex_d4.Def_FD1D_V5_TrajectoryBounds
import Definitions.hex_f8.hex_0a.Def_FD1D_Refresh
import Definitions.hex_8b.hex_e8.Def_FD1D_V5_JoinedTrajectory
import Theorems.hex_1d.hex_d7.Thm_FD1D_V5_ContinuousProcess_coordinateRefreshSupply_location
import Theorems.hex_b2.hex_ac.Thm_FD1D_V5_ContinuousProcess_coordinateRefreshSupply_leaf
import Theorems.hex_09.hex_67.Thm_FD1D_V5_ContinuousProcess_joinedInitializationTerminal_location
import Theorems.hex_53.hex_2b.Thm_FD1D_V5_ContinuousProcess_joinedInitializationTerminal_leaf
import Theorems.hex_6b.hex_ea.Thm_FD1D_V5_ContinuousProcess_joinedInitializationTerminal_countState
import Theorems.hex_0b.hex_ec.Thm_FD1D_V5_ContinuousProcess_joinedInitializationStepCost_eq
import Theorems.hex_17.hex_2d.Thm_FD1D_V5_ContinuousProcess_sum_joinedInitializationStepCost
import Theorems.hex_d2.hex_7c.Thm_FD1D_V5_ContinuousProcess_integral_joinedTrajectoryAverageCost
import Theorems.hex_fd.hex_30.Thm_FD1D_BellmanCertificate_DPoly_coeffs_ofNat
import Theorems.hex_90.hex_ce.Thm_FD1D_BellmanCertificate_DPoly_coeffs_one
import Theorems.hex_57.hex_82.Thm_FD1D_BellmanCertificate_DPoly_coeffs_zero
import Theorems.hex_cd.hex_d6.Thm_FD1D_BellmanCertificate_DPoly_evalCoeffs_cons
import Theorems.hex_85.hex_dd.Thm_FD1D_BellmanCertificate_DPoly_evalCoeffs_nil
import Theorems.hex_72.hex_38.Thm_FD1D_BellmanCertificate_DPoly_eval_const
import Theorems.hex_db.hex_57.Thm_FD1D_BellmanCertificate_DPoly_eval_zero
import Theorems.hex_d3.hex_df.Thm_FD1D_BellmanCertificate_eval1_add
import Theorems.hex_ab.hex_43.Thm_FD1D_BellmanCertificate_eval1_mul
import Theorems.hex_bc.hex_fa.Thm_FD1D_BellmanCertificate_eval1_neg
import Theorems.hex_ae.hex_e1.Thm_FD1D_BellmanCertificate_eval1_one
import Theorems.hex_ef.hex_34.Thm_FD1D_BellmanCertificate_eval1_pow
import Theorems.hex_3c.hex_1d.Thm_FD1D_BellmanCertificate_eval1_zero
import Theorems.hex_f3.hex_29.Thm_FD1D_BellmanCertificate_eval2_add
import Theorems.hex_83.hex_f8.Thm_FD1D_BellmanCertificate_eval2_mul
import Theorems.hex_8e.hex_32.Thm_FD1D_BellmanCertificate_eval2_neg
import Theorems.hex_03.hex_3b.Thm_FD1D_BellmanCertificate_eval2_one
import Theorems.hex_83.hex_ef.Thm_FD1D_BellmanCertificate_eval2_pow
import Theorems.hex_0b.hex_88.Thm_FD1D_BellmanCertificate_eval2_zero
import Theorems.hex_7b.hex_a3.Thm_FD1D_BellmanCertificate_eval3_U
import Theorems.hex_a4.hex_e7.Thm_FD1D_BellmanCertificate_eval3_V
import Theorems.hex_ff.hex_53.Thm_FD1D_BellmanCertificate_eval3_Z
import Theorems.hex_86.hex_55.Thm_FD1D_BellmanCertificate_eval3_add
import Theorems.hex_34.hex_4a.Thm_FD1D_BellmanCertificate_eval3_fifty
import Theorems.hex_c5.hex_90.Thm_FD1D_BellmanCertificate_eval3_four
import Theorems.hex_e4.hex_ab.Thm_FD1D_BellmanCertificate_eval3_mul
import Theorems.hex_2e.hex_01.Thm_FD1D_BellmanCertificate_eval3_neg
import Theorems.hex_27.hex_74.Thm_FD1D_BellmanCertificate_eval3_one
import Theorems.hex_2b.hex_45.Thm_FD1D_BellmanCertificate_eval3_pow
import Theorems.hex_d5.hex_66.Thm_FD1D_BellmanCertificate_eval3_seven
import Theorems.hex_c7.hex_08.Thm_FD1D_BellmanCertificate_eval3_sixHundred
import Theorems.hex_d4.hex_a7.Thm_FD1D_BellmanCertificate_eval3_sub
import Theorems.hex_7e.hex_76.Thm_FD1D_BellmanCertificate_eval3_three
import Theorems.hex_1b.hex_a1.Thm_FD1D_BellmanCertificate_eval3_twelve
import Theorems.hex_16.hex_4e.Thm_FD1D_BellmanCertificate_eval3_twentyFive
import Theorems.hex_bf.hex_d6.Thm_FD1D_BellmanCertificate_eval3_two
import Theorems.hex_99.hex_fb.Thm_FD1D_BellmanCertificate_eval3_zero
import Theorems.hex_0b.hex_ea.Thm_FD1D_DeletionRule_kernel_apply
import Theorems.hex_c2.hex_fc.Thm_FD1D_DyadicMass_uniformArrivalMass_piecewiseCDF
import Theorems.hex_2a.hex_bc.Thm_FD1D_DyadicMass_uniformArrivalMass_quantile
import Theorems.hex_d4.hex_cc.Thm_FD1D_FiniteKernel_integral_toKernel
import Theorems.hex_92.hex_aa.Thm_FD1D_FiniteKernel_rowLaw_mass
import Theorems.hex_49.hex_d6.Thm_FD1D_FiniteKernel_toKernel_apply
import Theorems.hex_7c.hex_28.Thm_FD1D_FiniteKernel_toKernel_apply_singleton
import Theorems.hex_34.hex_37.Thm_FD1D_FiniteKernel_toMeasure_step
import Theorems.hex_cd.hex_98.Thm_FD1D_FiniteLaw_expect_const
import Theorems.hex_6a.hex_61.Thm_FD1D_FiniteLaw_integral_toMeasure_eq_expect
import Theorems.hex_36.hex_8d.Thm_FD1D_FiniteLaw_mass_product
import Theorems.hex_37.hex_2c.Thm_FD1D_FiniteLaw_timeAverage_mass
import Theorems.hex_d9.hex_f4.Thm_FD1D_FiniteLaw_timeLiftPerm_apply
import Theorems.hex_56.hex_b4.Thm_FD1D_FiniteLaw_toMeasure_apply_singleton
import Theorems.hex_2c.hex_08.Thm_FD1D_FiniteLaw_toMeasure_map
import Theorems.hex_4b.hex_6e.Thm_FD1D_FiniteLaw_toMeasure_product
import Theorems.hex_e3.hex_8f.Thm_FD1D_FiniteLaw_toMeasure_real_singleton
import Theorems.hex_2d.hex_fa.Thm_FD1D_FiniteLaw_toPMF_apply
import Theorems.hex_97.hex_2b.Thm_FD1D_HierarchicalDynamics_deletionRule_prob
import Theorems.hex_d5.hex_40.Thm_FD1D_HierarchicalDynamics_inBlock_eq_false
import Theorems.hex_1f.hex_09.Thm_FD1D_HierarchicalDynamics_inBlock_eq_true
import Theorems.hex_91.hex_76.Thm_FD1D_HierarchicalDynamics_kernel_apply
import Theorems.hex_27.hex_01.Thm_FD1D_HierarchicalDynamics_stateDyadicMassAt_leaf_probability
import Theorems.hex_96.hex_85.Thm_FD1D_HierarchicalPolicy_hazard_leftChild
import Theorems.hex_7e.hex_e1.Thm_FD1D_HierarchicalPolicy_hazard_rightChild
import Theorems.hex_6b.hex_05.Thm_FD1D_HierarchicalPolicy_hazard_root
import Theorems.hex_df.hex_97.Thm_FD1D_HierarchicalPolicy_intervalMass_leftChild
import Theorems.hex_a9.hex_dd.Thm_FD1D_HierarchicalPolicy_intervalMass_rightChild
import Theorems.hex_34.hex_8e.Thm_FD1D_HierarchicalPolicy_intervalMass_root
import Theorems.hex_84.hex_00.Thm_FD1D_RefreshSupply_refresh_countState
import Theorems.hex_c3.hex_1d.Thm_FD1D_RefreshSupply_refresh_countState_at_card
import Theorems.hex_05.hex_52.Thm_FD1D_RefreshSupply_refresh_leaf
import Theorems.hex_f5.hex_43.Thm_FD1D_RefreshSupply_refresh_location
import Theorems.hex_7b.hex_17.Thm_FD1D_SupplyConfiguration_canonicalFallback_val
import Theorems.hex_fd.hex_a8.Thm_FD1D_SupplyConfiguration_countState_apply
import Theorems.hex_23.hex_db.Thm_FD1D_SupplyConfiguration_ofCountState_countState
import Theorems.hex_c1.hex_fa.Thm_FD1D_SupplyConfiguration_ofCountState_leafCount
import Theorems.hex_bb.hex_d5.Thm_FD1D_SupplyConfiguration_ofCountState_location
import Theorems.hex_e4.hex_93.Thm_FD1D_TreeSymmetry_inventoryPerm_singleton
import Theorems.hex_13.hex_94.Thm_FD1D_TreeSymmetry_permuteLaw_mass
import Theorems.hex_16.hex_68.Thm_FD1D_TreeSymmetry_stateAggregate_eq_aggregatedInventory
import Theorems.hex_30.hex_86.Thm_FD1D_V5_ContinuousProcess_initialProcessLawFrom_eq_product
import Theorems.hex_a8.hex_e8.Thm_FD1D_V5_ContinuousProcess_processSquaredCost_eq_sq
import Theorems.hex_89.hex_71.Thm_FD1D_V5_ContinuousProcess_refreshed_average_expected_cost_le
import Theorems.hex_5a.hex_fc.Thm_FD1D_V5_Dynamics_actualLeafStep_countState
import Theorems.hex_6f.hex_c8.Thm_FD1D_V5_Dynamics_actualStep_countState
import Theorems.hex_4d.hex_1f.Thm_FD1D_V5_Dynamics_deletionRule_prob
import Theorems.hex_ba.hex_cb.Thm_FD1D_V5_Dynamics_kernel_apply
import Theorems.hex_53.hex_25.Thm_FD1D_V5_Transport_stateDyadicMassAt_leaf_probability
import Theorems.hex_82.hex_59.Thm_FD1D_V5_TreePolicy_intervalMass_leftChild
import Theorems.hex_4f.hex_27.Thm_FD1D_V5_TreePolicy_intervalMass_rightChild
import Theorems.hex_7e.hex_84.Thm_FD1D_V5_TreePolicy_intervalMass_root
import Theorems.hex_02.hex_30.Thm_FD1D_V5_TreePolicy_rate_leftChild
import Theorems.hex_d7.hex_d3.Thm_FD1D_V5_TreePolicy_rate_rightChild
import Theorems.hex_94.hex_10.Thm_FD1D_V5_TreePolicy_rate_root
import Theorems.hex_1d.hex_a6.Thm_FD1D_V5_parameterA_pos
import Theorems.hex_69.hex_d7.Thm_FD1D_V5_spatialCount_spatialStep
import Theorems.hex_38.hex_66.Thm_FD1D_V5_toConfiguration_countState
import Theorems.hex_93.hex_3c.Thm_FD1D_V5_toConfiguration_leaf
import Theorems.hex_9c.hex_f0.Thm_FD1D_V5_toConfiguration_location
import Theorems.hex_57.hex_3d.Thm_FD1D_V5_toConfiguration_spatialStep
import Theorems.hex_dc.hex_fb.Thm_FD1D_assignmentCount_perm
import Theorems.hex_5b.hex_40.Thm_FD1D_harmonicPotential_zero
import Theorems.hex_05.hex_a3.Thm_FD1D_initializationMatchingCost_le_card
import Theorems.hex_fe.hex_c7.Thm_FD1D_inventoryStatePerm_count
import Theorems.hex_a4.hex_87.Thm_FD1D_inventoryStatePerm_image_count
import Theorems.hex_29.hex_ca.Thm_FD1D_leafCount_eq_pow
import Theorems.hex_0b.hex_18.Thm_FD1D_natFloor_parameterRatio
import Theorems.hex_ae.hex_16.Thm_FD1D_parameterA_pos
import Theorems.hex_87.hex_3e.Thm_FD1D_policyA_eq_parameterA
import Theorems.hex_92.hex_93.Thm_FD1D_refreshCountLaw_at_card
import Theorems.hex_f3.hex_64.Thm_FD1D_refreshedLaw_mass
import Theorems.hex_fc.hex_50.Thm_FD1D_scheduledInitializationStepCost_eq
import Theorems.hex_b5.hex_75.Thm_FD1D_weightedLevel_zero
attribute [local simp] FD1D.BellmanCertificate.DPoly.coeffs_ofNat
attribute [local simp] FD1D.BellmanCertificate.DPoly.coeffs_one
attribute [local simp] FD1D.BellmanCertificate.DPoly.coeffs_zero
attribute [local simp] FD1D.BellmanCertificate.DPoly.evalCoeffs_cons
attribute [local simp] FD1D.BellmanCertificate.DPoly.evalCoeffs_nil
attribute [local simp] FD1D.BellmanCertificate.DPoly.eval_const
attribute [local simp] FD1D.BellmanCertificate.DPoly.eval_zero
attribute [local simp] FD1D.BellmanCertificate.eval1_add
attribute [local simp] FD1D.BellmanCertificate.eval1_mul
attribute [local simp] FD1D.BellmanCertificate.eval1_neg
attribute [local simp] FD1D.BellmanCertificate.eval1_one
attribute [local simp] FD1D.BellmanCertificate.eval1_pow
attribute [local simp] FD1D.BellmanCertificate.eval1_zero
attribute [local simp] FD1D.BellmanCertificate.eval2_add
attribute [local simp] FD1D.BellmanCertificate.eval2_mul
attribute [local simp] FD1D.BellmanCertificate.eval2_neg
attribute [local simp] FD1D.BellmanCertificate.eval2_one
attribute [local simp] FD1D.BellmanCertificate.eval2_pow
attribute [local simp] FD1D.BellmanCertificate.eval2_zero
attribute [local simp] FD1D.BellmanCertificate.eval3_U
attribute [local simp] FD1D.BellmanCertificate.eval3_V
attribute [local simp] FD1D.BellmanCertificate.eval3_Z
attribute [local simp] FD1D.BellmanCertificate.eval3_add
attribute [local simp] FD1D.BellmanCertificate.eval3_fifty
attribute [local simp] FD1D.BellmanCertificate.eval3_four
attribute [local simp] FD1D.BellmanCertificate.eval3_mul
attribute [local simp] FD1D.BellmanCertificate.eval3_neg
attribute [local simp] FD1D.BellmanCertificate.eval3_one
attribute [local simp] FD1D.BellmanCertificate.eval3_pow
attribute [local simp] FD1D.BellmanCertificate.eval3_seven
attribute [local simp] FD1D.BellmanCertificate.eval3_sixHundred
attribute [local simp] FD1D.BellmanCertificate.eval3_sub
attribute [local simp] FD1D.BellmanCertificate.eval3_three
attribute [local simp] FD1D.BellmanCertificate.eval3_twelve
attribute [local simp] FD1D.BellmanCertificate.eval3_twentyFive
attribute [local simp] FD1D.BellmanCertificate.eval3_two
attribute [local simp] FD1D.BellmanCertificate.eval3_zero
attribute [local simp] FD1D.DeletionRule.kernel_apply
attribute [local simp] FD1D.DyadicMass.uniformArrivalMass_piecewiseCDF
attribute [local simp] FD1D.DyadicMass.uniformArrivalMass_quantile
attribute [local simp] FD1D.FiniteKernel.integral_toKernel
attribute [local simp] FD1D.FiniteKernel.rowLaw_mass
attribute [local simp] FD1D.FiniteKernel.toKernel_apply
attribute [local simp] FD1D.FiniteKernel.toKernel_apply_singleton
attribute [local simp] FD1D.FiniteKernel.toMeasure_step
attribute [local simp] FD1D.FiniteLaw.expect_const
attribute [local simp] FD1D.FiniteLaw.integral_toMeasure_eq_expect
attribute [local simp] FD1D.FiniteLaw.mass_product
attribute [local simp] FD1D.FiniteLaw.timeAverage_mass
attribute [local simp] FD1D.FiniteLaw.timeLiftPerm_apply
attribute [local simp] FD1D.FiniteLaw.toMeasure_apply_singleton
attribute [local simp] FD1D.FiniteLaw.toMeasure_map
attribute [local simp] FD1D.FiniteLaw.toMeasure_product
attribute [local simp] FD1D.FiniteLaw.toMeasure_real_singleton
attribute [local simp] FD1D.FiniteLaw.toPMF_apply
attribute [local simp] FD1D.HierarchicalDynamics.deletionRule_prob
attribute [local simp] FD1D.HierarchicalDynamics.inBlock_eq_false
attribute [local simp] FD1D.HierarchicalDynamics.inBlock_eq_true
attribute [local simp] FD1D.HierarchicalDynamics.kernel_apply
attribute [local simp] FD1D.HierarchicalDynamics.stateDyadicMassAt_leaf_probability
attribute [local simp] FD1D.HierarchicalPolicy.hazard_leftChild
attribute [local simp] FD1D.HierarchicalPolicy.hazard_rightChild
attribute [local simp] FD1D.HierarchicalPolicy.hazard_root
attribute [local simp] FD1D.HierarchicalPolicy.intervalMass_leftChild
attribute [local simp] FD1D.HierarchicalPolicy.intervalMass_rightChild
attribute [local simp] FD1D.HierarchicalPolicy.intervalMass_root
attribute [local simp] FD1D.RefreshSupply.refresh_countState
attribute [local simp] FD1D.RefreshSupply.refresh_countState_at_card
attribute [local simp] FD1D.RefreshSupply.refresh_leaf
attribute [local simp] FD1D.RefreshSupply.refresh_location
attribute [local simp] FD1D.SupplyConfiguration.canonicalFallback_val
attribute [local simp] FD1D.SupplyConfiguration.countState_apply
attribute [local simp] FD1D.SupplyConfiguration.ofCountState_countState
attribute [local simp] FD1D.SupplyConfiguration.ofCountState_leafCount
attribute [local simp] FD1D.SupplyConfiguration.ofCountState_location
attribute [local simp] FD1D.TreeSymmetry.inventoryPerm_singleton
attribute [local simp] FD1D.TreeSymmetry.permuteLaw_mass
attribute [local simp] FD1D.TreeSymmetry.stateAggregate_eq_aggregatedInventory
attribute [local simp] FD1D.V5.ContinuousProcess.initialProcessLawFrom_eq_product
attribute [local simp] FD1D.V5.ContinuousProcess.processSquaredCost_eq_sq
attribute [local simp] FD1D.V5.Dynamics.actualLeafStep_countState
attribute [local simp] FD1D.V5.Dynamics.actualStep_countState
attribute [local simp] FD1D.V5.Dynamics.deletionRule_prob
attribute [local simp] FD1D.V5.Dynamics.kernel_apply
attribute [local simp] FD1D.V5.Transport.stateDyadicMassAt_leaf_probability
attribute [local simp] FD1D.V5.TreePolicy.intervalMass_leftChild
attribute [local simp] FD1D.V5.TreePolicy.intervalMass_rightChild
attribute [local simp] FD1D.V5.TreePolicy.intervalMass_root
attribute [local simp] FD1D.V5.TreePolicy.rate_leftChild
attribute [local simp] FD1D.V5.TreePolicy.rate_rightChild
attribute [local simp] FD1D.V5.TreePolicy.rate_root
attribute [local simp] FD1D.V5.spatialCount_spatialStep
attribute [local simp] FD1D.V5.toConfiguration_countState
attribute [local simp] FD1D.V5.toConfiguration_leaf
attribute [local simp] FD1D.V5.toConfiguration_location
attribute [local simp] FD1D.V5.toConfiguration_spatialStep
attribute [local simp] FD1D.assignmentCount_perm
attribute [local simp] FD1D.harmonicPotential_zero
attribute [local simp] FD1D.inventoryStatePerm_count
attribute [local simp] FD1D.inventoryStatePerm_image_count
attribute [local simp] FD1D.leafCount_eq_pow
attribute [local simp] FD1D.natFloor_parameterRatio
attribute [local simp] FD1D.policyA_eq_parameterA
attribute [local simp] FD1D.refreshCountLaw_at_card
attribute [local simp] FD1D.refreshedLaw_mass
attribute [local simp] FD1D.scheduledInitializationStepCost_eq
attribute [local simp] FD1D.weightedLevel_zero


attribute [local simp] FD1D.V5.ContinuousProcess.coordinateRefreshSupply_location
attribute [local simp] FD1D.V5.ContinuousProcess.coordinateRefreshSupply_leaf
attribute [local simp] FD1D.V5.ContinuousProcess.joinedInitializationTerminal_location
attribute [local simp] FD1D.V5.ContinuousProcess.joinedInitializationTerminal_leaf
attribute [local simp] FD1D.V5.ContinuousProcess.joinedInitializationTerminal_countState
attribute [local simp] FD1D.V5.ContinuousProcess.joinedInitializationStepCost_eq
attribute [local simp] FD1D.V5.ContinuousProcess.sum_joinedInitializationStepCost

set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}
namespace FD1D.V5.ContinuousProcess
theorem _root_.solution
    {m N : ℕ} (hm : 1 ≤ m) (hN : 2 * m ^ 2 ≤ N)
    (initial : RefreshSupply (treeDepth m) m)
    (demand : Fin m → ℝ)
    (hdemand : ∀ j, demand j ∈ Set.Icc (0 : ℝ) 1) :
    (∫ path : ℕ → ProcessState m,
        joinedTrajectoryAverageCost initial demand
          (parameterA m : ℝ) (by omega) N path
          ∂trajectoryLaw
            (L := treeDepth m) (m := m)
            (parameterA m : ℝ)
            (SupplyConfiguration.canonicalFallback (by omega))) ≤
      9 * (parameterA m : ℝ) / (m : ℝ) := by
  rw [integral_joinedTrajectoryAverageCost]
  have hmpos : 0 < m := by omega
  have hmN : m ≤ N := by
    have hmm : m ≤ m ^ 2 := by nlinarith
    omega
  have hS : m ^ 2 ≤ N - m := by
    have hmm : m ≤ m ^ 2 := by nlinarith
    omega
  have havg := refreshed_average_expected_cost_le hm hS
  let costSum : ℝ :=
    ∑ t ∈ Finset.range (N - m),
      trajectoryExpectedCost
        (L := treeDepth m) (m := m) (parameterA m : ℝ) hmpos
        (SupplyConfiguration.canonicalFallback hmpos) t
  have hSpos : 0 < N - m := by
    have : 0 < m ^ 2 := pow_pos hmpos 2
    omega
  have hSreal : 0 < ((N - m : ℕ) : ℝ) := by
    exact_mod_cast hSpos
  have hsum :
      costSum ≤ ((N - m : ℕ) : ℝ) *
        ((17 / 2) * (parameterA m : ℝ) / (m : ℝ)) := by
    have h := (div_le_iff₀ hSreal).mp
      (by simpa [costSum] using havg)
    simpa [mul_comm] using h
  have hinit : initializationMatchingCost initial demand ≤ (m : ℝ) :=
    initializationMatchingCost_le_card initial demand hdemand
  have hNreal : 0 < (N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le hmpos hmN)
  have hmreal : 0 < (m : ℝ) := by
    exact_mod_cast hmpos
  have haNat : 1 ≤ parameterA m := parameterA_pos hm
  have hareal : 1 ≤ (parameterA m : ℝ) := by
    exact_mod_cast haNat
  have hSleN : ((N - m : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.sub_le N m
  have hNquad : 2 * (m : ℝ) ^ 2 ≤ (N : ℝ) := by
    exact_mod_cast hN
  have hAS :
      (parameterA m : ℝ) * ((N - m : ℕ) : ℝ) ≤
        (parameterA m : ℝ) * (N : ℝ) := by
    gcongr
  have hquadA :
      (m : ℝ) ^ 2 ≤
        (1 / 2 : ℝ) * (parameterA m : ℝ) * (N : ℝ) := by
    have hhalf : (m : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * (N : ℝ) := by
      nlinarith
    have hnonneg : 0 ≤ (N : ℝ) := hNreal.le
    nlinarith [mul_nonneg (sub_nonneg.mpr hareal) hnonneg]
  change
    (initializationMatchingCost initial demand + costSum) / (N : ℝ) ≤ _
  apply (div_le_iff₀ hNreal).2
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hmreal).2
  calc
    (initializationMatchingCost initial demand + costSum) * (m : ℝ) ≤
        ((m : ℝ) + ((N - m : ℕ) : ℝ) *
          ((17 / 2) * (parameterA m : ℝ) / (m : ℝ))) *
            (m : ℝ) := by
      gcongr
    _ ≤ 9 * (parameterA m : ℝ) * (N : ℝ) := by
      field_simp [hmreal.ne']
      nlinarith
end FD1D.V5.ContinuousProcess
