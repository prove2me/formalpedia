-- Prove2me | Theorems.hex_0b.hex_d3.Thm_FD1D_TreeSymmetry_stateAggregate_count_leafSwapWithGap
-- name    : FD1D.TreeSymmetry.stateAggregate_count_leafSwapWithGap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:54:28.674267+00:00
-- url     : https://prove2.me/theorems/0bd3c44e-855d-436e-93f1-d51ad49567f3
-- title:
--   Tree Symmetry: state Aggregate count leaf Swap With Gap
-- statement:
--   The Tree Symmetry construction uses the state Aggregate count leaf Swap With Gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L845-L853
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L845-L853

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard

theorem FD1D.TreeSymmetry.stateAggregate_count_leafSwapWithGap
    {d L m : ℕ} (v : DyadicNode d) (r : ℕ)
    (hlevel : (d + 1) + r = L)
    (x : InventoryState (DyadicNode L) m) (w : DyadicNode L) :
    (stateAggregate (inventorySwapWithGap v r hlevel x)).count L
        (leafSwapWithGap v r hlevel w) =
      (stateAggregate x).count L w := by sorry
