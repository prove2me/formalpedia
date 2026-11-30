-- Prove2me | Theorems.hex_2e.hex_6b.Thm_FD1D_TreeSymmetry_policy_imbalance_strictAncestor
-- name    : FD1D.TreeSymmetry.policy_imbalance_strictAncestor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:54:19.081402+00:00
-- url     : https://prove2.me/theorems/2e6b4ade-5fc6-4280-af3d-f3c2c2aac41b
-- title:
--   Tree Symmetry: policy imbalance strict Ancestor
-- statement:
--   A strict ancestor's deletion coefficient is unchanged.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L821-L830
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L821-L830

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard

theorem FD1D.TreeSymmetry.policy_imbalance_strictAncestor
    {d n m : ℕ} (v : DyadicNode d)
    (x : InventoryState (DyadicNode ((d + 1) + n)) m)
    (a : ℝ) {k : ℕ} (hkd : k < d) (w : DyadicNode k) :
    HierarchicalPolicy.imbalance
        (stateAggregate (inventoryPerm (subtreeSwap v n) x)) a k w =
      HierarchicalPolicy.imbalance (stateAggregate x) a k w := by sorry
