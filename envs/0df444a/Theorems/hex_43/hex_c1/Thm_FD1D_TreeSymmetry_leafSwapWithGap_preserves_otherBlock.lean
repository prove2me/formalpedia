-- Prove2me | Theorems.hex_43.hex_c1.Thm_FD1D_TreeSymmetry_leafSwapWithGap_preserves_otherBlock
-- name    : FD1D.TreeSymmetry.leafSwapWithGap_preserves_otherBlock
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:53:32.860592+00:00
-- url     : https://prove2.me/theorems/43c183d7-715b-5eb6-9260-778b55a79318
-- title:
--   Tree Symmetry: leaf Swap With Gap preserves other Block
-- statement:
--   The Tree Symmetry construction uses the leaf Swap With Gap preserves other Block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L491-L501
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L491-L501

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry

theorem FD1D.TreeSymmetry.leafSwapWithGap_preserves_otherBlock
    {d L : ℕ} (v : DyadicNode d) (r : ℕ)
    (hlevel : (d + 1) + r = L)
    (u : DyadicNode (d + 1))
    (hleft : u ≠ leftChild v) (hright : u ≠ rightChild v)
    (w : DyadicNode L) :
    leafSwapWithGap v r hlevel w ∈
        leafBlock (show d + 1 ≤ L by omega) u ↔
      w ∈ leafBlock (show d + 1 ≤ L by omega) u := by sorry
