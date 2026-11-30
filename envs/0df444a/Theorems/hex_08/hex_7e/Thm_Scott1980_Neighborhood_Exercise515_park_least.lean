-- Prove2me | Theorems.hex_08.hex_7e.Thm_Scott1980_Neighborhood_Exercise515_park_least
-- name    : Scott1980.Neighborhood.Exercise515.park_least
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:51.201129+00:00
-- url     : https://prove2.me/theorems/087ee123-f600-5cad-9dee-33a9ba98d7f6
-- title:
--   Exercise515: park least
-- statement:
--   **Exercise 5.15(2), leastness.** Any solution `(x, y)` of the system dominates `(x₀, y₀)`. Hence
--   `(x₀, y₀)` is the *least* solution, and `x₀ = (a ∪ b·a*·b)*·(c ∪ b·a*·d)` as claimed. The proof is
--   Gaussian elimination: solve the second equation for `y` by `arden`, substitute, apply `arden`
--   again.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise515.lean#L235-L283
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise515.lean#L235-L283

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.FreeMonoid.Basic
import Definitions.hex_37.hex_4d.Def_Scott1980_Neighborhood_Exercise515
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise515
open Pointwise
open Scott1980.Neighborhood.Exercise414
variable {S : Type*} [Monoid S]

theorem Scott1980.Neighborhood.Exercise515.park_least (a b c d : Set S) {x y : Set S}
    (hx : x = a * x ∪ b * y ∪ c) (hy : y = b * x ∪ a * y ∪ d) :
    parkX a b c d ⊆ x ∧ parkY a b c d ⊆ y := by sorry
