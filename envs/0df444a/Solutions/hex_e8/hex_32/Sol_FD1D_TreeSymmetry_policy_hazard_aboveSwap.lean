-- Prove2me | solution 1 for FD1D.TreeSymmetry.policy_hazard_aboveSwap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:18:58.234043+00:00
-- url     : https://prove2.me/submissions/4dfc936f-f8fb-45f5-acda-edd48ba12e6b

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Theorems.hex_38.hex_88.Thm_FD1D_TreeSymmetry_stateAggregate_count_aboveSwap
import Theorems.hex_96.hex_85.Thm_FD1D_HierarchicalPolicy_hazard_leftChild
import Theorems.hex_7e.hex_e1.Thm_FD1D_HierarchicalPolicy_hazard_rightChild
attribute [local simp] FD1D.HierarchicalPolicy.hazard_leftChild
attribute [local simp] FD1D.HierarchicalPolicy.hazard_rightChild



set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard
namespace FD1D.TreeSymmetry
theorem _root_.solution
    {d n m : ℕ} (v : DyadicNode d)
    (x : InventoryState (DyadicNode ((d + 1) + n)) m)
    (a : ℝ) {k : ℕ} (hkd : k ≤ d) (w : DyadicNode k) :
    HierarchicalPolicy.hazard
        (stateAggregate (inventoryPerm (subtreeSwap v n) x)) a k w =
      HierarchicalPolicy.hazard (stateAggregate x) a k w := by
  induction k with
  | zero =>
      have hw : w = dyadicRoot := Fin.eq_zero w
      subst w
      rfl
  | succ k ih =>
      let z := (childrenEquiv k).symm w
      have hz : childrenEquiv k z = w :=
        (childrenEquiv k).apply_symm_apply w
      rw [← hz]
      rcases z with ⟨u, side⟩
      have hparent := ih (by omega) u
      have hleft :=
        stateAggregate_count_aboveSwap v x (k := k + 1)
          (by omega) (leftChild u)
      have hright :=
        stateAggregate_count_aboveSwap v x (k := k + 1)
          (by omega) (rightChild u)
      fin_cases side
      · change
          HierarchicalPolicy.hazard
              (stateAggregate (inventoryPerm (subtreeSwap v n) x)) a
              (k + 1) (leftChild u) =
            HierarchicalPolicy.hazard (stateAggregate x) a
              (k + 1) (leftChild u)
        rw [HierarchicalPolicy.hazard_leftChild,
          HierarchicalPolicy.hazard_leftChild, hparent, hleft, hright]
      · change
          HierarchicalPolicy.hazard
              (stateAggregate (inventoryPerm (subtreeSwap v n) x)) a
              (k + 1) (rightChild u) =
            HierarchicalPolicy.hazard (stateAggregate x) a
              (k + 1) (rightChild u)
        rw [HierarchicalPolicy.hazard_rightChild,
          HierarchicalPolicy.hazard_rightChild, hparent, hleft, hright]
end FD1D.TreeSymmetry
