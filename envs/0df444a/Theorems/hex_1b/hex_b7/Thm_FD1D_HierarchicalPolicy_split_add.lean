-- Prove2me | Theorems.hex_1b.hex_b7.Thm_FD1D_HierarchicalPolicy_split_add
-- name    : FD1D.HierarchicalPolicy.split_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:59:06.82311+00:00
-- url     : https://prove2.me/theorems/1bb717d0-c249-44f2-b823-a5beab9fa197
-- title:
--   Hierarchical Policy: split add
-- statement:
--   The Hierarchical Policy construction uses the split add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L134-L137
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L134-L137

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

theorem FD1D.HierarchicalPolicy.split_add (I : AggregatedInventory L m) {a : ℝ} (ha : 0 < a)
    (d : ℕ) (v : DyadicNode d) :
    splitLeft I a d v + splitRight I a d v = 1 := by sorry
