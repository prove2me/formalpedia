-- Prove2me | Theorems.hex_2d.hex_b8.Thm_Scott1980_Neighborhood_splitU_p0_lt
-- name    : Scott1980.Neighborhood.splitU_p0_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:53:15.925219+00:00
-- url     : https://prove2.me/theorems/2db8d8e2-e4c9-5570-967f-8d70ddbf8eaf
-- title:
--   Neighborhood: split U p0 lt
-- statement:
--   The first pair `p₀` of `canonCode n`'s presenting list is non-degenerate, `p₀.1 < p₀.2`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L225-L228
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L225-L228

import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.splitU_p0_lt (n : ℕ) :
    (decodeRatPair (firstElemCode (canonCode n))).1 < (decodeRatPair (firstElemCode (canonCode n))).2 := by sorry
