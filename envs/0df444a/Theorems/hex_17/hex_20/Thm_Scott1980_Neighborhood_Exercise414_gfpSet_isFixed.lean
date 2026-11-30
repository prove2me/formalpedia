-- Prove2me | Theorems.hex_17.hex_20.Thm_Scott1980_Neighborhood_Exercise414_gfpSet_isFixed
-- name    : Scott1980.Neighborhood.Exercise414.gfpSet_isFixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:52:01.306208+00:00
-- url     : https://prove2.me/theorems/1720c5e4-f876-5ff8-9262-39b01c0419a2
-- title:
--   Exercise414: gfp Set is Fixed
-- statement:
--   **Exercise 4.14 (Scott 1981, PRG-19).** `gfpSet f` is a fixed point: `f(g) = g`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise414.lean#L56-L60
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise414.lean#L56-L60

import Mathlib.Data.Set.Basic
import Mathlib.Order.Monotone.Basic
import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise414
variable {A : Type*}

theorem Scott1980.Neighborhood.Exercise414.gfpSet_isFixed (f : Set A → Set A) (hf : Monotone f) :
    f (gfpSet f) = gfpSet f := by sorry
