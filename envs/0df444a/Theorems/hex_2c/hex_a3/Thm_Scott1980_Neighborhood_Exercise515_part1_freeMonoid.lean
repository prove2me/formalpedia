-- Prove2me | Theorems.hex_2c.hex_a3.Thm_Scott1980_Neighborhood_Exercise515_part1_freeMonoid
-- name    : Scott1980.Neighborhood.Exercise515.part1_freeMonoid
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:59:19.936416+00:00
-- url     : https://prove2.me/theorems/2ca32602-8432-5143-9568-09271c4a34fa
-- title:
--   Exercise515: part1 free Monoid
-- statement:
--   The free semigroup `{0,1}*` of the exercise. Part (1) holds here as a special case.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise515.lean#L189-L192
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise515.lean#L189-L192

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.FreeMonoid.Basic
import Definitions.hex_37.hex_4d.Def_Scott1980_Neighborhood_Exercise515
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise515
open Pointwise
open Scott1980.Neighborhood.Exercise414
variable {S : Type*} [Monoid S]

theorem Scott1980.Neighborhood.Exercise515.part1_freeMonoid (e e' : FreeMonoid Bool) :
    lfpSet (fun w => ({e} : Set (FreeMonoid Bool)) * w ∪ {e'})
      = star ({e} : Set (FreeMonoid Bool)) * {e'} := by sorry
