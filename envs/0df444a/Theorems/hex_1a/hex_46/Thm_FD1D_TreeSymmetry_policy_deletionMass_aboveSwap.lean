-- Prove2me | Theorems.hex_1a.hex_46.Thm_FD1D_TreeSymmetry_policy_deletionMass_aboveSwap
-- name    : FD1D.TreeSymmetry.policy_deletionMass_aboveSwap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:53:51.792349+00:00
-- url     : https://prove2.me/theorems/1a464398-2cc0-5933-b788-bcee7e05a7e9
-- title:
--   Tree Symmetry: policy deletion Mass above Swap
-- statement:
--   Deletion masses at and above the swapped node are unchanged.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L774-L783
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L774-L783

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard

theorem FD1D.TreeSymmetry.policy_deletionMass_aboveSwap
    {d n m : ℕ} (v : DyadicNode d)
    (x : InventoryState (DyadicNode ((d + 1) + n)) m)
    (a : ℝ) {k : ℕ} (hkd : k ≤ d) (w : DyadicNode k) :
    HierarchicalPolicy.deletionMass
        (stateAggregate (inventoryPerm (subtreeSwap v n) x)) a k w =
      HierarchicalPolicy.deletionMass (stateAggregate x) a k w := by sorry
