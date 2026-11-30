-- Prove2me | Theorems.hex_2e.hex_38.Thm_Scott1980_Neighborhood_Exercise414_lfpSet_isFixed
-- name    : Scott1980.Neighborhood.Exercise414.lfpSet_isFixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:30:28.006895+00:00
-- url     : https://prove2.me/theorems/2e38f9f4-37c6-57a0-9172-f0bb2f73bcb8
-- title:
--   Exercise414: lfp Set is Fixed
-- statement:
--   **Exercise 4.13(2) (Scott 1981, PRG-19).** `lfpSet f` is a fixed point: `f(b) = b`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise414.lean#L84-L88
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise414.lean#L84-L88

import Mathlib.Data.Set.Basic
import Mathlib.Order.Monotone.Basic
import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise414
variable {A : Type*}

theorem Scott1980.Neighborhood.Exercise414.lfpSet_isFixed (f : Set A → Set A) (hf : Monotone f) :
    f (lfpSet f) = lfpSet f := by sorry
