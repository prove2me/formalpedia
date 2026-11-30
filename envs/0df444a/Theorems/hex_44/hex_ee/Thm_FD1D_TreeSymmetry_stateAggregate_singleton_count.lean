-- Prove2me | Theorems.hex_44.hex_ee.Thm_FD1D_TreeSymmetry_stateAggregate_singleton_count
-- name    : FD1D.TreeSymmetry.stateAggregate_singleton_count
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:53:21.07763+00:00
-- url     : https://prove2.me/theorems/44ee3c0f-e4da-4059-b239-1909c3dece13
-- title:
--   Tree Symmetry: state Aggregate singleton count
-- statement:
--   The Tree Symmetry construction uses the state Aggregate singleton count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L288-L294
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L288-L294

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry

theorem FD1D.TreeSymmetry.stateAggregate_singleton_count
    {L k : ℕ} (w : DyadicNode L) (hkL : k ≤ L)
    (u : DyadicNode k) :
    (stateAggregate (singletonInventoryState w)).count k u =
      if w ∈ leafBlock hkL u then 1 else 0 := by sorry
