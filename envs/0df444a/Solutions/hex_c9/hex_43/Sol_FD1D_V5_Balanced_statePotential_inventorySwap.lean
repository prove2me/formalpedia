-- Prove2me | solution 1 for FD1D.V5.Balanced.statePotential_inventorySwap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:37:53.846055+00:00
-- url     : https://prove2.me/submissions/6a19126f-43db-41ba-91a6-d40cfb0d8059

import Definitions.hex_66.hex_0a.Def_FD1D_V5_CostBounds
import Definitions.hex_a6.hex_38.Def_FD1D_V5_Balanced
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
import Theorems.hex_cd.hex_98.Thm_FD1D_FiniteLaw_expect_const
import Theorems.hex_37.hex_2c.Thm_FD1D_FiniteLaw_timeAverage_mass
import Theorems.hex_d9.hex_f4.Thm_FD1D_FiniteLaw_timeLiftPerm_apply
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
import Theorems.hex_fd.hex_a8.Thm_FD1D_SupplyConfiguration_countState_apply
import Theorems.hex_e4.hex_93.Thm_FD1D_TreeSymmetry_inventoryPerm_singleton
import Theorems.hex_13.hex_94.Thm_FD1D_TreeSymmetry_permuteLaw_mass
import Theorems.hex_38.hex_88.Thm_FD1D_TreeSymmetry_stateAggregate_count_aboveSwap
import Theorems.hex_98.hex_2a.Thm_FD1D_TreeSymmetry_stateAggregate_count_subtreeSwap
import Theorems.hex_16.hex_68.Thm_FD1D_TreeSymmetry_stateAggregate_eq_aggregatedInventory
import Theorems.hex_4d.hex_1f.Thm_FD1D_V5_Dynamics_deletionRule_prob
import Theorems.hex_ba.hex_cb.Thm_FD1D_V5_Dynamics_kernel_apply
import Theorems.hex_53.hex_25.Thm_FD1D_V5_Transport_stateDyadicMassAt_leaf_probability
import Theorems.hex_82.hex_59.Thm_FD1D_V5_TreePolicy_intervalMass_leftChild
import Theorems.hex_4f.hex_27.Thm_FD1D_V5_TreePolicy_intervalMass_rightChild
import Theorems.hex_7e.hex_84.Thm_FD1D_V5_TreePolicy_intervalMass_root
import Theorems.hex_02.hex_30.Thm_FD1D_V5_TreePolicy_rate_leftChild
import Theorems.hex_d7.hex_d3.Thm_FD1D_V5_TreePolicy_rate_rightChild
import Theorems.hex_94.hex_10.Thm_FD1D_V5_TreePolicy_rate_root
import Theorems.hex_dc.hex_fb.Thm_FD1D_assignmentCount_perm
import Theorems.hex_5b.hex_40.Thm_FD1D_harmonicPotential_zero
import Theorems.hex_fe.hex_c7.Thm_FD1D_inventoryStatePerm_count
import Theorems.hex_a4.hex_87.Thm_FD1D_inventoryStatePerm_image_count
import Theorems.hex_29.hex_ca.Thm_FD1D_leafCount_eq_pow
import Theorems.hex_0b.hex_18.Thm_FD1D_natFloor_parameterRatio
import Theorems.hex_87.hex_3e.Thm_FD1D_policyA_eq_parameterA
import Theorems.hex_f3.hex_64.Thm_FD1D_refreshedLaw_mass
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
attribute [local simp] FD1D.FiniteLaw.expect_const
attribute [local simp] FD1D.FiniteLaw.timeAverage_mass
attribute [local simp] FD1D.FiniteLaw.timeLiftPerm_apply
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
attribute [local simp] FD1D.SupplyConfiguration.countState_apply
attribute [local simp] FD1D.TreeSymmetry.inventoryPerm_singleton
attribute [local simp] FD1D.TreeSymmetry.permuteLaw_mass
attribute [local simp] FD1D.TreeSymmetry.stateAggregate_eq_aggregatedInventory
attribute [local simp] FD1D.V5.Dynamics.deletionRule_prob
attribute [local simp] FD1D.V5.Dynamics.kernel_apply
attribute [local simp] FD1D.V5.Transport.stateDyadicMassAt_leaf_probability
attribute [local simp] FD1D.V5.TreePolicy.intervalMass_leftChild
attribute [local simp] FD1D.V5.TreePolicy.intervalMass_rightChild
attribute [local simp] FD1D.V5.TreePolicy.intervalMass_root
attribute [local simp] FD1D.V5.TreePolicy.rate_leftChild
attribute [local simp] FD1D.V5.TreePolicy.rate_rightChild
attribute [local simp] FD1D.V5.TreePolicy.rate_root
attribute [local simp] FD1D.assignmentCount_perm
attribute [local simp] FD1D.harmonicPotential_zero
attribute [local simp] FD1D.inventoryStatePerm_count
attribute [local simp] FD1D.inventoryStatePerm_image_count
attribute [local simp] FD1D.leafCount_eq_pow
attribute [local simp] FD1D.natFloor_parameterRatio
attribute [local simp] FD1D.policyA_eq_parameterA
attribute [local simp] FD1D.refreshedLaw_mass
attribute [local simp] FD1D.weightedLevel_zero


section
namespace FD1D.V5.Balanced
noncomputable section
open scoped BigOperators
variable {L m : ℕ}
private theorem descendantLevelPotential_inventoryPerm_subtreeSwap
    {d n m : ℕ} (v : DyadicNode d)
    (x : InventoryState (DyadicNode ((d + 1) + n)) m)
    (a : ℝ) {r : ℕ} (hrn : r ≤ n) :
    (∑ w : DyadicNode ((d + 1) + r),
        (nodeMass ((d + 1) + r) w) ^ 2 *
          harmonicPotential (a / 2)
            ((Dynamics.aggregatedInventory
              (FD1D.TreeSymmetry.inventoryPerm
                (FD1D.TreeSymmetry.subtreeSwap v n) x)).count
                  ((d + 1) + r) w)) =
      ∑ w : DyadicNode ((d + 1) + r),
        (nodeMass ((d + 1) + r) w) ^ 2 *
          harmonicPotential (a / 2)
            ((Dynamics.aggregatedInventory x).count
              ((d + 1) + r) w) := by
  rw [← Equiv.sum_comp
    (FD1D.TreeSymmetry.subtreeSwap v r)
    (fun w : DyadicNode ((d + 1) + r) =>
      (nodeMass ((d + 1) + r) w) ^ 2 *
        harmonicPotential (a / 2)
          ((Dynamics.aggregatedInventory
            (FD1D.TreeSymmetry.inventoryPerm
              (FD1D.TreeSymmetry.subtreeSwap v n) x)).count
                ((d + 1) + r) w))]
  apply Finset.sum_congr rfl
  intro w hw
  have hcount :=
    FD1D.TreeSymmetry.stateAggregate_count_subtreeSwap
      v x hrn w
  have hmass :
      nodeMass ((d + 1) + r)
          (FD1D.TreeSymmetry.subtreeSwap v r w) =
        nodeMass ((d + 1) + r) w := by
    simp [nodeMass]
  rw [hmass]
  congr 2
private theorem levelPotential_inventoryPerm_subtreeSwap
    {d n m : ℕ} (v : DyadicNode d)
    (x : InventoryState (DyadicNode ((d + 1) + n)) m)
    (a : ℝ) (j : ℕ) (hj : j < (d + 1) + n) :
    (∑ w : DyadicNode (j + 1),
        (nodeMass (j + 1) w) ^ 2 *
          harmonicPotential (a / 2)
            ((Dynamics.aggregatedInventory
              (FD1D.TreeSymmetry.inventoryPerm
                (FD1D.TreeSymmetry.subtreeSwap v n) x)).count
                  (j + 1) w)) =
      ∑ w : DyadicNode (j + 1),
        (nodeMass (j + 1) w) ^ 2 *
          harmonicPotential (a / 2)
            ((Dynamics.aggregatedInventory x).count (j + 1) w) := by
  by_cases hjd : j < d
  · apply Finset.sum_congr rfl
    intro w hw
    congr 2
    simpa only
        [← FD1D.TreeSymmetry.stateAggregate_eq_aggregatedInventory] using
      FD1D.TreeSymmetry.stateAggregate_count_aboveSwap
        v x (show j + 1 ≤ d by omega) w
  · have hdj : d ≤ j := by omega
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hdj
    have hrn : r ≤ n := by omega
    have hdepth : (d + r) + 1 = (d + 1) + r := by omega
    have h :=
      descendantLevelPotential_inventoryPerm_subtreeSwap v x a hrn
    rw [← hdepth] at h
    exact h
private theorem statePotential_inventoryPerm_subtreeSwap
    {d n m : ℕ} (v : DyadicNode d)
    (x : InventoryState (DyadicNode ((d + 1) + n)) m)
    (a : ℝ) :
    Dynamics.statePotential a
        (FD1D.TreeSymmetry.inventoryPerm
          (FD1D.TreeSymmetry.subtreeSwap v n) x) =
      Dynamics.statePotential a x := by
  unfold Dynamics.statePotential globalHarmonicPotential Dynamics.countLabel
  apply Finset.sum_congr rfl
  intro j hj
  exact levelPotential_inventoryPerm_subtreeSwap
    v x a j (Finset.mem_range.mp hj)
end
end FD1D.V5.Balanced
end

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Balanced
noncomputable section
open scoped BigOperators
variable {L m : ℕ}
namespace FD1D.V5.Balanced
theorem _root_.solution
    {d L m : ℕ} (hdL : d < L) (v : DyadicNode d)
    (a : ℝ) (x : InventoryState (DyadicNode L) m) :
    Dynamics.statePotential a
        (FD1D.TreeSymmetry.inventorySwap hdL v x) =
      Dynamics.statePotential a x := by
  obtain ⟨r, rfl⟩ :=
    Nat.exists_eq_add_of_le (show d + 1 ≤ L by omega)
  have hleaf :
      FD1D.TreeSymmetry.leafSwap
          (show d < (d + 1) + r by omega) v =
        FD1D.TreeSymmetry.subtreeSwap v r := by
    unfold FD1D.TreeSymmetry.leafSwap
    simpa using
      (FD1D.TreeSymmetry.leafSwapWithGap_rfl (n := r) v)
  rw [FD1D.TreeSymmetry.inventorySwap, hleaf]
  exact statePotential_inventoryPerm_subtreeSwap v x a
end FD1D.V5.Balanced
