-- Prove2me | Theorems.hex_13.hex_11.Thm_Scott1980_Neighborhood_Exercise515_smul_union
-- name    : Scott1980.Neighborhood.Exercise515.smul_union
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:55:51.712777+00:00
-- url     : https://prove2.me/theorems/13110c20-a27a-4cc7-8643-342a2e11b85b
-- title:
--   Exercise515: smul union
-- statement:
--   Left distributivity `a·(b ∪ c) = a·b ∪ a·c` (choice-free).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise515.lean#L71-L79
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise515.lean#L71-L79

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.FreeMonoid.Basic
import Definitions.hex_37.hex_4d.Def_Scott1980_Neighborhood_Exercise515
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise515
open Pointwise
open Scott1980.Neighborhood.Exercise414
variable {S : Type*} [Monoid S]

theorem Scott1980.Neighborhood.Exercise515.smul_union (a b c : Set S) : a * (b ∪ c) = a * b ∪ a * c := by sorry
