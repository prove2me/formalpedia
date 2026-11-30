-- Prove2me | solution 1 for FD1D.V5.Transport.stateDyadicMass_nodeCoefficient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:30:02.157056+00:00
-- url     : https://prove2.me/submissions/74deac9d-25e7-4201-88c0-7229b5aebee7

import Definitions.hex_c1.hex_f5.Def_FD1D_V5_Energy
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
import Definitions.hex_64.hex_39.Def_FD1D_V5_Transport
import Theorems.hex_53.hex_25.Thm_FD1D_V5_Transport_stateDyadicMassAt_leaf_probability
import Theorems.hex_aa.hex_6c.Thm_FD1D_V5_Transport_stateDyadicMassAt_rootCoefficient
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
import Theorems.hex_51.hex_3b.Thm_FD1D_HierarchicalDynamics_stateDyadicMassAt_rootCoefficient
import Theorems.hex_96.hex_85.Thm_FD1D_HierarchicalPolicy_hazard_leftChild
import Theorems.hex_7e.hex_e1.Thm_FD1D_HierarchicalPolicy_hazard_rightChild
import Theorems.hex_6b.hex_05.Thm_FD1D_HierarchicalPolicy_hazard_root
import Theorems.hex_df.hex_97.Thm_FD1D_HierarchicalPolicy_intervalMass_leftChild
import Theorems.hex_a9.hex_dd.Thm_FD1D_HierarchicalPolicy_intervalMass_rightChild
import Theorems.hex_34.hex_8e.Thm_FD1D_HierarchicalPolicy_intervalMass_root
import Theorems.hex_fd.hex_a8.Thm_FD1D_SupplyConfiguration_countState_apply
import Theorems.hex_e4.hex_93.Thm_FD1D_TreeSymmetry_inventoryPerm_singleton
import Theorems.hex_13.hex_94.Thm_FD1D_TreeSymmetry_permuteLaw_mass
import Theorems.hex_16.hex_68.Thm_FD1D_TreeSymmetry_stateAggregate_eq_aggregatedInventory
import Theorems.hex_4d.hex_1f.Thm_FD1D_V5_Dynamics_deletionRule_prob
import Theorems.hex_ba.hex_cb.Thm_FD1D_V5_Dynamics_kernel_apply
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


attribute [local simp] FD1D.V5.Transport.stateDyadicMassAt_leaf_probability
section
namespace FD1D.V5.Transport
noncomputable section
open scoped BigOperators
open Set MeasureTheory
variable {L m : ℕ}
@[simp] private theorem appendDyadicNode_zero
    {d : ℕ} (v : DyadicNode d) :
    appendDyadicNode v (0 : DyadicNode 0) = v := by
  apply Fin.ext
  simp [appendDyadicNode]
private theorem appendDyadicNode_leftNode_heq
    {d k : ℕ} (v : DyadicNode d) (j : CompleteHaarNode k) :
    appendDyadicNode v (DyadicMass.leftNode j).2 ≍
      appendDyadicNode (leftChild v) j.2 := by
  apply (Fin.heq_ext_iff (by
    congr 1
    simp [DyadicMass.leftNode]
    omega)).2
  simp only [appendDyadicNode, DyadicMass.leftNode, leftChild_val]
  simp only [Fin.val_succ, pow_succ]
  ring
private theorem appendDyadicNode_rightNode_heq
    {d k : ℕ} (v : DyadicNode d) (j : CompleteHaarNode k) :
    appendDyadicNode v (DyadicMass.rightNode j).2 ≍
      appendDyadicNode (rightChild v) j.2 := by
  apply (Fin.heq_ext_iff (by
    congr 1
    simp [DyadicMass.rightNode]
    omega)).2
  simp only [appendDyadicNode, DyadicMass.rightNode, rightChild_val]
  simp only [Fin.val_succ, pow_succ]
  ring
private theorem completeHaarNode_cases
    {k : ℕ} (i : CompleteHaarNode (k + 1)) :
    i = ⟨⟨0, Nat.zero_lt_succ k⟩, (0 : DyadicNode 0)⟩ ∨
      (∃ j : CompleteHaarNode k, i = DyadicMass.leftNode j) ∨
      ∃ j : CompleteHaarNode k, i = DyadicMass.rightNode j := by
  rcases i with ⟨⟨d, hd⟩, w⟩
  cases d with
  | zero =>
      left
      congr 1
      exact Fin.eq_zero w
  | succ r =>
      have hrk : r < k := by omega
      let depth : Fin k := ⟨r, hrk⟩
      by_cases hw : w.val < 2 ^ r
      · right
        left
        let u : Fin (2 ^ r) := ⟨w.val, hw⟩
        refine ⟨⟨depth, u⟩, ?_⟩
        apply Sigma.ext
        · apply Fin.ext
          simp [DyadicMass.leftNode, depth]
        · apply (Fin.heq_ext_iff
            (by simp [DyadicMass.leftNode, depth])).2
          rfl
      · right
        right
        have hwlt : w.val < 2 ^ (r + 1) := w.isLt
        have hpow : 2 ^ (r + 1) = 2 ^ r * 2 := by
          rw [pow_succ]
        have hu : w.val - 2 ^ r < 2 ^ r := by omega
        let u : Fin (2 ^ r) := ⟨w.val - 2 ^ r, hu⟩
        refine ⟨⟨depth, u⟩, ?_⟩
        apply Sigma.ext
        · apply Fin.ext
          simp [DyadicMass.rightNode, depth]
        · apply (Fin.heq_ext_iff
            (by simp [DyadicMass.rightNode, depth])).2
          dsimp [u, DyadicMass.rightNode, depth]
          omega
private theorem imbalance_eq_of_depth_node_heq
    (I : AggregatedInventory L m) (a : ℝ)
    {d e : ℕ} (hde : d = e)
    (v : DyadicNode d) (w : DyadicNode e) (hvw : v ≍ w) :
    TreePolicy.imbalance I a d v =
      TreePolicy.imbalance I a e w := by
  subst e
  rw [eq_of_heq hvw]
private theorem stateDyadicMassAt_nodeCoefficient
    (a : ℝ) (x : InventoryState (DyadicNode L) m)
    {d k : ℕ} (hdk : d + k ≤ L) (v : DyadicNode d)
    (i : CompleteHaarNode k) :
    (stateDyadicMassAt a x d k v).nodeCoefficient i =
      TreePolicy.imbalance (Dynamics.aggregatedInventory x) a
        (d + i.1.val) (appendDyadicNode v i.2) := by
  induction k generalizing d with
  | zero => exact Fin.elim0 i.1
  | succ k ih =>
      rcases completeHaarNode_cases i with hi | hi | hi
      · subst i
        rw [stateDyadicMassAt_succ]
        simp only [DyadicMass.nodeCoefficient,
          DyadicMass.nodeChildMasses,
          Nat.add_zero, appendDyadicNode_zero]
        exact stateDyadicMassAt_rootCoefficient a x hdk v
      · rcases hi with ⟨j, rfl⟩
        rw [stateDyadicMassAt_succ,
          DyadicMass.nodeCoefficient_leftNode,
          ih (d := d + 1) (by omega) (leftChild v) j]
        apply imbalance_eq_of_depth_node_heq
        · simp [DyadicMass.leftNode]
          omega
        · exact (appendDyadicNode_leftNode_heq v j).symm
      · rcases hi with ⟨j, rfl⟩
        rw [stateDyadicMassAt_succ,
          DyadicMass.nodeCoefficient_rightNode,
          ih (d := d + 1) (by omega) (rightChild v) j]
        apply imbalance_eq_of_depth_node_heq
        · simp [DyadicMass.rightNode]
          omega
        · exact (appendDyadicNode_rightNode_heq v j).symm
end
end FD1D.V5.Transport
end

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Transport
noncomputable section
open scoped BigOperators
open Set MeasureTheory
variable {L m : ℕ}
namespace FD1D.V5.Transport
theorem _root_.solution
    (a : ℝ) (x : InventoryState (DyadicNode L) m)
    (i : CompleteHaarNode L) :
    (stateDyadicMass a x).nodeCoefficient i =
      TreePolicy.imbalance (Dynamics.aggregatedInventory x) a
        i.1.val i.2 := by
  rw [stateDyadicMass,
    stateDyadicMassAt_nodeCoefficient a x (by omega) dyadicRoot i]
  congr 2
  · omega
  · apply (Fin.heq_ext_iff (by simp)).2
    simp [appendDyadicNode, dyadicRoot]
end FD1D.V5.Transport
