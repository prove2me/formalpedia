-- Prove2me | Theorems.hex_25.hex_3b.Thm_Scott1980_Neighborhood_yFold_found_iff
-- name    : Scott1980.Neighborhood.yFold_found_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:01:17.846282+00:00
-- url     : https://prove2.me/theorems/253b17ca-400b-581b-a0e5-b02a6640ec34
-- title:
--   Neighborhood: y Fold found iff
-- statement:
--   **The "found" flag exactly tracks existence of a non-junk bit-source below `N`.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L892-L916
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L892-L916

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.yFold_found_iff (n : ℕ) :
    ∀ N, (yFold P n N).unpair.1 = 1 ↔ ∃ i < N, atomUEmpty P (n + 1) (i + 2 ^ n) = 0 := by sorry
