-- Prove2me | Theorems.hex_17.hex_17.Thm_Scott1980_Neighborhood_Exercise714_repred_range_primrec
-- name    : Scott1980.Neighborhood.Exercise714.repred_range_primrec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:09:33.035692+00:00
-- url     : https://prove2.me/theorems/1717c7d3-bac6-5c98-b7ad-92186a21e206
-- title:
--   Exercise714: repred range primrec
-- statement:
--   **The range of a primitive recursive function is recursively enumerable.** The relation
--   `r i = n` is recursively decidable (`RecDecidable.natEq`), and `∃ i, r i = n` is its projection, so
--   it is r.e. by definition of `REPred`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise714.lean#L75-L80
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise714.lean#L75-L80

import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_90.hex_63.Def_Scott1980_Neighborhood_Exercise714
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise714
open NeighborhoodSystem Domain.Recursive Scott1980.Neighborhood

theorem Scott1980.Neighborhood.Exercise714.repred_range_primrec {r : ℕ → ℕ} (hr : Nat.Primrec r) :
    REPred (fun n => ∃ i, r i = n) := by sorry
