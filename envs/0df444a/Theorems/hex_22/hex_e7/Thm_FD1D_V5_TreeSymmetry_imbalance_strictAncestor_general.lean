-- Prove2me | Theorems.hex_22.hex_e7.Thm_FD1D_V5_TreeSymmetry_imbalance_strictAncestor_general
-- name    : FD1D.V5.TreeSymmetry.imbalance_strictAncestor_general
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:00:15.364164+00:00
-- url     : https://prove2.me/theorems/22e76078-98c9-529b-b5a5-b292b06ca335
-- title:
--   Tree Symmetry: imbalance strict Ancestor general
-- statement:
--   The Tree Symmetry construction uses the imbalance strict Ancestor general property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Symmetry.lean#L393-L401
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Symmetry.lean#L393-L401

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.TreeSymmetry
noncomputable section
open FD1D.TreeSymmetry
open LocalPolicy
variable {L m : ℕ}

theorem FD1D.V5.TreeSymmetry.imbalance_strictAncestor_general
    {d L m : ℕ} (hdL : d < L) (v : DyadicNode d)
    (x : InventoryState (DyadicNode L) m) (a : ℝ)
    {k : ℕ} (hkd : k < d) (w : DyadicNode k) :
    TreePolicy.imbalance
        (Dynamics.aggregatedInventory (inventorySwap hdL v x)) a k w =
      TreePolicy.imbalance (Dynamics.aggregatedInventory x) a k w := by sorry
