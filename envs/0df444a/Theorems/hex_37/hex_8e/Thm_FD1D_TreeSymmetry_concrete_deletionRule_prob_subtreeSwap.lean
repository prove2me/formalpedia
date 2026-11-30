-- Prove2me | Theorems.hex_37.hex_8e.Thm_FD1D_TreeSymmetry_concrete_deletionRule_prob_subtreeSwap
-- name    : FD1D.TreeSymmetry.concrete_deletionRule_prob_subtreeSwap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:55:08.412626+00:00
-- url     : https://prove2.me/theorems/378e2619-facc-5948-a6de-598d8b84110c
-- title:
--   Tree Symmetry: concrete deletion Rule prob subtree Swap
-- statement:
--   The Tree Symmetry construction uses the concrete deletion Rule prob subtree Swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L1049-L1065
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L1049-L1065

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard

theorem FD1D.TreeSymmetry.concrete_deletionRule_prob_subtreeSwap
    {d n m : ℕ} (v : DyadicNode d)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode ((d + 1) + n)) m)
    (w : DyadicNode ((d + 1) + n)) :
    (HierarchicalDynamics.deletionRule a ha hm).prob
        (inventoryPerm (subtreeSwap v n) x) (subtreeSwap v n w) =
      (HierarchicalDynamics.deletionRule a ha hm).prob x w := by sorry
