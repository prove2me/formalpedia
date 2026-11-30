-- Prove2me | Theorems.hex_2c.hex_1d.Thm_Scott1980_Neighborhood_genAtom_empty_iff
-- name    : Scott1980.Neighborhood.genAtom_empty_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:11:03.794142+00:00
-- url     : https://prove2.me/theorems/2c1da865-5e31-548e-8e10-f1e57b7cfe68
-- title:
--   Neighborhood: gen Atom empty iff
-- statement:
--   **Part 6c's headline result.** `genAtom`-emptiness (for the reindexed enumeration `e P`, at any
--   sign sequence `δ` and depth `n`) reduces to `DAtom (P0 P)`-emptiness at the `posnegList`
--   accumulator — which Part 5's `DAtom_recDecidable (P0 P)` already decides, in the codes of *any*
--   list representing `(posnegList δ n).1`/`.2`. What remains for Part 6e is exactly to realize
--   `posnegList δ n`'s two components as *codes*, primitively in `n` and a code for `δ`'s first `n`
--   bits — composing that with `DAtom_recDecidable (P0 P)`'s extracted decider then decides
--   `genAtom`-emptiness outright, with no need to redo any of Part 5's meet-fold machinery.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88b.lean#L202-L205
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88b.lean#L202-L205

import Definitions.hex_da.hex_40.Def_Scott1980_Neighborhood_DAtomDecidable
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.genAtom_empty_iff (δ : ℕ → Bool) (n : ℕ) :
    genAtom (idxSet (e P)) Set.univ δ n = ∅ ↔
      DAtom (P0 P) (posnegList δ n).1 (posnegList δ n).2 = ∅ := by sorry
