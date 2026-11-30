-- Prove2me | Theorems.hex_2f.hex_ae.Thm_FD1D_HierarchicalPolicy_leaf_deletionMass_eq_zero_of_count_eq_zero
-- name    : FD1D.HierarchicalPolicy.leaf_deletionMass_eq_zero_of_count_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:48:51.746774+00:00
-- url     : https://prove2.me/theorems/2fae0ace-1309-4b68-b51a-173e7fdcd679
-- title:
--   Hierarchical Policy: leaf deletion Mass eq zero of count eq zero
-- statement:
--   The Hierarchical Policy construction uses the leaf deletion Mass eq zero of count eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L243-L247
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L243-L247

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

theorem FD1D.HierarchicalPolicy.leaf_deletionMass_eq_zero_of_count_eq_zero
    (I : AggregatedInventory L m) (a : ℝ) (v : DyadicNode L)
    (hv : I.count L v = 0) :
    deletionMass I a L v = 0 := by sorry
