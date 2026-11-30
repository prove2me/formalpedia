-- Prove2me | Theorems.hex_1f.hex_ee.Thm_Scott1980_Neighborhood_decodeRat_encodeRat
-- name    : Scott1980.Neighborhood.decodeRat_encodeRat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:48:23.530132+00:00
-- url     : https://prove2.me/theorems/1fee4b8b-86f9-54b8-97b4-7b7bf683a93b
-- title:
--   Neighborhood: decode Rat encode Rat
-- statement:
--   **Exact round trip**: `decodeRat (encodeRat q) = q` for *every* `q : ℚ`, via `mkRat_self`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L87-L92
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L87-L92

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.decodeRat_encodeRat (q : ℚ) : decodeRat (encodeRat q) = q := by sorry
