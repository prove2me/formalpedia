-- Prove2me | Theorems.hex_44.hex_1f.Thm_Scott1980_Neighborhood_Exercise516_expand_tmList
-- name    : Scott1980.Neighborhood.Exercise516.expand_tmList
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:14:31.520559+00:00
-- url     : https://prove2.me/theorems/441f76a2-2286-57a7-aea4-5f4b479e98df
-- title:
--   Exercise516: expand tm List
-- statement:
--   **The morphism step on prefixes.** `expand (tmList m) = tmList (2m)`: applying the Thue–Morse
--   morphism to a length-`m` prefix yields the length-`2m` prefix — this is exactly the even/odd parity
--   recurrence in disguise.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L188-L196
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L188-L196

import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
import Mathlib.Data.Nat.Bits
import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419

theorem Scott1980.Neighborhood.Exercise516.expand_tmList (m : ℕ) : expand (tmList m) = tmList (2 * m) := by sorry
