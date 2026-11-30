-- Prove2me | Theorems.hex_0c.hex_45.Thm_FD1D_V5_Balanced_lawInvariant_inventorySwap
-- name    : FD1D.V5.Balanced.lawInvariant_inventorySwap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:48:29.258949+00:00
-- url     : https://prove2.me/theorems/0c45fbc3-a74b-5c89-97dd-065f72163f35
-- title:
--   Balanced: law Invariant inventory Swap
-- statement:
--   The maximizer law is invariant under every child-subtree swap.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Balanced.lean#L198-L210
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Balanced.lean#L198-L210

import Definitions.hex_66.hex_0a.Def_FD1D_V5_CostBounds
import Definitions.hex_a6.hex_38.Def_FD1D_V5_Balanced
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Balanced
noncomputable section
open scoped BigOperators
variable {L m : ℕ}

theorem FD1D.V5.Balanced.lawInvariant_inventorySwap
    {d L m : ℕ} (hdL : d < L) (v : DyadicNode d) (a : ℝ) :
    FiniteKernel.LawInvariant (law L m a)
      (FD1D.TreeSymmetry.inventorySwap hdL v) := by sorry
