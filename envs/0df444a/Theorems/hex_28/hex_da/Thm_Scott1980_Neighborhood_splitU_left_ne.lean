-- Prove2me | Theorems.hex_28.hex_da.Thm_Scott1980_Neighborhood_splitU_left_ne
-- name    : Scott1980.Neighborhood.splitU_left_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:10:08.307653+00:00
-- url     : https://prove2.me/theorems/28dac7a2-7783-5469-9d5b-31d9841438f8
-- title:
--   Neighborhood: split U left ne
-- statement:
--   **Theorem 8.8(b) Part 4, properness (left)**: `splitULeft n` is a *proper* subset of `Xₙ`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L303-L309
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L303-L309

import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.splitU_left_ne (n : ℕ) : UX (splitULeft n) ≠ UX n := by sorry
