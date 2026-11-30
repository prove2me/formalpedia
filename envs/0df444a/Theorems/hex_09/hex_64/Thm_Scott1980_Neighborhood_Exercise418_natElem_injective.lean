-- Prove2me | Theorems.hex_09.hex_64.Thm_Scott1980_Neighborhood_Exercise418_natElem_injective
-- name    : Scott1980.Neighborhood.Exercise418.natElem_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:01:06.187396+00:00
-- url     : https://prove2.me/theorems/0964bf20-66c9-46be-b1fe-54e008a31237
-- title:
--   Exercise418: nat Elem injective
-- statement:
--   **Exercise 4.18 (Scott 1981, PRG-19).** The numerals are distinct: `n̂ = m̂ ⟹ n = m`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise418.lean#L87-L92
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise418.lean#L87-L92

import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
import Definitions.hex_5f.hex_ce.Def_Scott1980_Neighborhood_Exercise418
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise418
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap Example43

theorem Scott1980.Neighborhood.Exercise418.natElem_injective {n m : ℕ} (h : natElem n = natElem m) : n = m := by sorry
