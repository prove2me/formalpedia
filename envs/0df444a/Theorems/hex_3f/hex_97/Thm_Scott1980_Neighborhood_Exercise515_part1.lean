-- Prove2me | Theorems.hex_3f.hex_97.Thm_Scott1980_Neighborhood_Exercise515_part1
-- name    : Scott1980.Neighborhood.Exercise515.part1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:23:51.450479+00:00
-- url     : https://prove2.me/theorems/3f9700ec-7279-5d23-8f27-42760b1f8dcd
-- title:
--   Exercise515: part1
-- statement:
--   **Exercise 5.15(1).** The least fixed point of `z = {e}·z ∪ {e'}` is `e*·{e'}` (`star {e}` is
--   `e*` by `mem_star_singleton`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise515.lean#L183-L186
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise515.lean#L183-L186

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.FreeMonoid.Basic
import Definitions.hex_37.hex_4d.Def_Scott1980_Neighborhood_Exercise515
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise515
open Pointwise
open Scott1980.Neighborhood.Exercise414
variable {S : Type*} [Monoid S]

theorem Scott1980.Neighborhood.Exercise515.part1 (e e' : S) :
    lfpSet (fun w => ({e} : Set S) * w ∪ {e'}) = star ({e} : Set S) * {e'} := by sorry
