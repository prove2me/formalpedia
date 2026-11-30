-- Prove2me | Theorems.hex_2a.hex_f4.Thm_FD1D_TreeSymmetry_policy_hazard_subtreeSwap_zero
-- name    : FD1D.TreeSymmetry.policy_hazard_subtreeSwap_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:54:16.930298+00:00
-- url     : https://prove2.me/theorems/2af4c08b-a2e4-4462-9e8e-bb61c9858073
-- title:
--   Tree Symmetry: policy hazard subtree Swap zero
-- statement:
--   At the first level below `v`, hazards follow the child swap.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L598-L702
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L598-L702

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard

theorem FD1D.TreeSymmetry.policy_hazard_subtreeSwap_zero
    {d n m : ℕ} (v : DyadicNode d)
    (x : InventoryState (DyadicNode ((d + 1) + n)) m)
    (a : ℝ) (w : DyadicNode (d + 1)) :
    HierarchicalPolicy.hazard
        (stateAggregate (inventoryPerm (subtreeSwap v n) x)) a
        (d + 1) (subtreeSwap v 0 w) =
      HierarchicalPolicy.hazard (stateAggregate x) a (d + 1) w := by sorry
