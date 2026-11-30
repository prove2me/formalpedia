-- Prove2me | Theorems.hex_16.hex_68.Thm_FD1D_TreeSymmetry_stateAggregate_eq_aggregatedInventory
-- name    : FD1D.TreeSymmetry.stateAggregate_eq_aggregatedInventory
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T08:12:12.85487+00:00
-- url     : https://prove2.me/theorems/1668de20-a566-4ffe-8fc1-5fd289ad618f
-- title:
--   Tree Symmetry: state Aggregate eq aggregated Inventory
-- statement:
--   The Tree Symmetry construction uses the state Aggregate eq aggregated Inventory property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L1000-L1003
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L1000-L1003

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard

theorem FD1D.TreeSymmetry.stateAggregate_eq_aggregatedInventory
    {L m : ℕ} (x : InventoryState (DyadicNode L) m) :
    stateAggregate x = HierarchicalDynamics.aggregatedInventory x := by sorry

attribute [defeq] FD1D.TreeSymmetry.stateAggregate_eq_aggregatedInventory
