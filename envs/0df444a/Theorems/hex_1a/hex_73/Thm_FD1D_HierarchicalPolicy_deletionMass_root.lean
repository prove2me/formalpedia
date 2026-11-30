-- Prove2me | Theorems.hex_1a.hex_73.Thm_FD1D_HierarchicalPolicy_deletionMass_root
-- name    : FD1D.HierarchicalPolicy.deletionMass_root
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:33:48.739818+00:00
-- url     : https://prove2.me/theorems/1a73131f-c896-5942-95bd-1070ce731274
-- title:
--   Hierarchical Policy: deletion Mass root
-- statement:
--   The Hierarchical Policy construction uses the deletion Mass root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L210-L213
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L210-L213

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

theorem FD1D.HierarchicalPolicy.deletionMass_root (I : AggregatedInventory L m) (a : ℝ)
    (hm : 0 < m) :
    deletionMass I a 0 dyadicRoot = 1 := by sorry
