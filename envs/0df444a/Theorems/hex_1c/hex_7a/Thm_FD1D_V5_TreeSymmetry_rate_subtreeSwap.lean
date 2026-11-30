-- Prove2me | Theorems.hex_1c.hex_7a.Thm_FD1D_V5_TreeSymmetry_rate_subtreeSwap
-- name    : FD1D.V5.TreeSymmetry.rate_subtreeSwap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:00:42.502356+00:00
-- url     : https://prove2.me/theorems/1c7aaff5-54d3-4527-a3c8-9f3952c56ae5
-- title:
--   Tree Symmetry: rate subtree Swap
-- statement:
--   Rates at descendant nodes are transported by the subtree swap.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Symmetry.lean#L199-L268
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Symmetry.lean#L199-L268

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.TreeSymmetry
noncomputable section
open FD1D.TreeSymmetry
open LocalPolicy
variable {L m : ℕ}

theorem FD1D.V5.TreeSymmetry.rate_subtreeSwap
    {d n m : ℕ} (v : DyadicNode d)
    (x : InventoryState (DyadicNode ((d + 1) + n)) m)
    (a : ℝ) {r : ℕ} (hrn : r ≤ n)
    (w : DyadicNode ((d + 1) + r)) :
    TreePolicy.rate
        (Dynamics.aggregatedInventory
          (inventoryPerm (subtreeSwap v n) x)) a
        ((d + 1) + r) (subtreeSwap v r w) =
      TreePolicy.rate (Dynamics.aggregatedInventory x) a
        ((d + 1) + r) w := by sorry
