-- Prove2me | Theorems.hex_0c.hex_4a.Thm_FD1D_V5_TreeSymmetry_imbalance_swapNode_general
-- name    : FD1D.V5.TreeSymmetry.imbalance_swapNode_general
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:59:28.097913+00:00
-- url     : https://prove2.me/theorems/0c4a8506-9694-57d6-9493-80184b989fff
-- title:
--   Tree Symmetry: imbalance swap Node general
-- statement:
--   The Tree Symmetry construction uses the imbalance swap Node general property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Symmetry.lean#L384-L391
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Symmetry.lean#L384-L391

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.TreeSymmetry
noncomputable section
open FD1D.TreeSymmetry
open LocalPolicy
variable {L m : ℕ}

theorem FD1D.V5.TreeSymmetry.imbalance_swapNode_general
    {d L m : ℕ} (hdL : d < L) (v : DyadicNode d)
    (x : InventoryState (DyadicNode L) m) (a : ℝ) :
    TreePolicy.imbalance
        (Dynamics.aggregatedInventory (inventorySwap hdL v x)) a d v =
      -TreePolicy.imbalance (Dynamics.aggregatedInventory x) a d v := by sorry
