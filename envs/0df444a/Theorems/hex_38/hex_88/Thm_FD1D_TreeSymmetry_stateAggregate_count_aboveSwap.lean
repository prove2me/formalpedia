-- Prove2me | Theorems.hex_38.hex_88.Thm_FD1D_TreeSymmetry_stateAggregate_count_aboveSwap
-- name    : FD1D.TreeSymmetry.stateAggregate_count_aboveSwap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T08:39:16.073049+00:00
-- url     : https://prove2.me/theorems/3888ddf5-7d20-4f04-97d7-c14bc2d4e98e
-- title:
--   Tree Symmetry: state Aggregate count above Swap
-- statement:
--   Every count at or above the swapped node's depth is unchanged.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L395-L416
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L395-L416

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry

theorem FD1D.TreeSymmetry.stateAggregate_count_aboveSwap
    {d n m : ℕ} (v : DyadicNode d)
    (x : InventoryState (DyadicNode ((d + 1) + n)) m)
    {k : ℕ} (hkd : k ≤ d) (w : DyadicNode k) :
    (stateAggregate (inventoryPerm (subtreeSwap v n) x)).count k w =
      (stateAggregate x).count k w := by sorry
