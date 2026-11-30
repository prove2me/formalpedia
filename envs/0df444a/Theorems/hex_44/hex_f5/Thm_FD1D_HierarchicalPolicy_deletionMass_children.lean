-- Prove2me | Theorems.hex_44.hex_f5.Thm_FD1D_HierarchicalPolicy_deletionMass_children
-- name    : FD1D.HierarchicalPolicy.deletionMass_children
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:34:07.46089+00:00
-- url     : https://prove2.me/theorems/44f5061c-32bb-4699-9e28-af0e9d347fc5
-- title:
--   Hierarchical Policy: deletion Mass children
-- statement:
--   The Hierarchical Policy construction uses the deletion Mass children property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L200-L208
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L200-L208

import Definitions.hex_d2.hex_be.Def_FD1D_Hazard
import Definitions.hex_82.hex_8c.Def_FD1D_Tree
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
set_option autoImplicit true
open FD1D
noncomputable section
open FD1D.HierarchicalPolicy
open LocalHazard
variable {L m : ℕ}

theorem FD1D.HierarchicalPolicy.deletionMass_children (I : AggregatedInventory L m)
    {a : ℝ} (ha : 0 < a) (d : ℕ) (hdL : d < L)
    (v : DyadicNode d) :
    deletionMass I a d v =
      deletionMass I a (d + 1) (leftChild v) +
        deletionMass I a (d + 1) (rightChild v) := by sorry
