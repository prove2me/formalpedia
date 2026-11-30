-- Prove2me | Theorems.hex_0d.hex_f7.Thm_FD1D_TreeSymmetry_policy_deletionMass_subtreeSwapWithGap
-- name    : FD1D.TreeSymmetry.policy_deletionMass_subtreeSwapWithGap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:22:43.618262+00:00
-- url     : https://prove2.me/theorems/0df7cdaf-a656-5781-87da-26a4ee19cfcb
-- title:
--   Tree Symmetry: policy deletion Mass subtree Swap With Gap
-- statement:
--   The Tree Symmetry construction uses the policy deletion Mass subtree Swap With Gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L865-L876
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L865-L876

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard

theorem FD1D.TreeSymmetry.policy_deletionMass_subtreeSwapWithGap
    {d L m : ℕ} (v : DyadicNode d) (r : ℕ)
    (hlevel : (d + 1) + r = L)
    (x : InventoryState (DyadicNode L) m) (a : ℝ)
    {s : ℕ} (hsr : s ≤ r) (w : DyadicNode ((d + 1) + s)) :
    HierarchicalPolicy.deletionMass
        (stateAggregate (inventorySwapWithGap v r hlevel x)) a
        ((d + 1) + s) (subtreeSwap v s w) =
      HierarchicalPolicy.deletionMass (stateAggregate x) a
        ((d + 1) + s) w := by sorry
