-- Prove2me | Theorems.hex_18.hex_bd.Thm_FD1D_HierarchicalPolicy_bellmanValue_root_lower
-- name    : FD1D.HierarchicalPolicy.bellmanValue_root_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:00:30.500645+00:00
-- url     : https://prove2.me/theorems/18bd1ac1-761f-49c0-ba67-428db31c15a9
-- title:
--   Hierarchical Policy: bellman Value root lower
-- statement:
--   The Hierarchical Policy construction uses the bellman Value root lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L787-L801
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L787-L801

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

theorem FD1D.HierarchicalPolicy.bellmanValue_root_lower
    (I : AggregatedInventory L m) {a : ℝ}
    (ha : 0 < a) (hm : 0 < m) :
    -(1 / (3 * (m : ℝ) ^ 2)) ≤ bellmanValue I a 0 dyadicRoot := by sorry
