-- Prove2me | Theorems.hex_06.hex_8e.Thm_Scott1980_Neighborhood_Exercise515_star_mul_subset_prefixed
-- name    : Scott1980.Neighborhood.Exercise515.star_mul_subset_prefixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:15.761154+00:00
-- url     : https://prove2.me/theorems/068e2847-1103-5e12-8197-0d67dc1e5d4d
-- title:
--   Exercise515: star mul subset prefixed
-- statement:
--   For any prefixed point `w₀` of `w ↦ z·w ∪ v` (i.e. `z·w₀ ∪ v ⊆ w₀`), the candidate `z*·v` is
--   below `w₀`: the induction `zⁿ·v ⊆ w₀`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise515.lean#L129-L143
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise515.lean#L129-L143

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.FreeMonoid.Basic
import Definitions.hex_37.hex_4d.Def_Scott1980_Neighborhood_Exercise515
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise515
open Pointwise
open Scott1980.Neighborhood.Exercise414
variable {S : Type*} [Monoid S]

theorem Scott1980.Neighborhood.Exercise515.star_mul_subset_prefixed (z v x : Set S) (hx : z * x ∪ v ⊆ x) : star z * v ⊆ x := by sorry
