-- Prove2me | Theorems.hex_46.hex_47.Thm_Scott1980_Neighborhood_Exercise516_iterate_expand_cons
-- name    : Scott1980.Neighborhood.Exercise516.iterate_expand_cons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:14:23.599161+00:00
-- url     : https://prove2.me/theorems/46475618-25eb-57de-80e7-4154e32c3583
-- title:
--   Exercise516: iterate expand cons
-- statement:
--   Every iterate of `expand` from `[0]` starts with `0` (so `Φ` keeps acting as `expand`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L119-L124
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L119-L124

import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
import Mathlib.Data.Nat.Bits
import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419

theorem Scott1980.Neighborhood.Exercise516.iterate_expand_cons (k : ℕ) : ∃ ρ, (expand^[k] [false] : Str) = false :: ρ := by sorry
