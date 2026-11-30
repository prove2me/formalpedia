-- Prove2me | Theorems.hex_34.hex_9c.Thm_Scott1980_Neighborhood_Exercise421_upSet_zero
-- name    : Scott1980.Neighborhood.Exercise421.upSet_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:23:34.661819+00:00
-- url     : https://prove2.me/theorems/349c09c4-03be-5072-84b5-0edef5d94f1f
-- title:
--   Exercise421: up Set zero
-- statement:
--   `[0] = ℕ`: the recursion base of 4.13(3).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise421.lean#L118-L119
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise421.lean#L118-L119

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Tactic
import Definitions.hex_08.hex_76.Def_Scott1980_Neighborhood_Exercise421
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise421
open Scott1980.Neighborhood.Exercise414

theorem Scott1980.Neighborhood.Exercise421.upSet_zero : upSet 0 = Set.univ := by sorry
