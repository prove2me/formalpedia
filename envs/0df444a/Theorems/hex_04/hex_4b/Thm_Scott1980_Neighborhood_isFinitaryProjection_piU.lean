-- Prove2me | Theorems.hex_04.hex_4b.Thm_Scott1980_Neighborhood_isFinitaryProjection_piU
-- name    : Scott1980.Neighborhood.isFinitaryProjection_piU
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:21:43.786604+00:00
-- url     : https://prove2.me/theorems/044b32a0-186b-53c6-af3c-4759908d6000
-- title:
--   Neighborhood: is Finitary Projection pi U
-- statement:
--   **Exercise 8.27, in full: for `d` a polymorphic type, `Π(d)` is a type.** (In fact for *any*
--   `d` at all — see `isFinitaryProjection_piD`.) This is the exercise's own statement, the last exercise
--   in the book, closed.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L829-L830
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L829-L830

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.isFinitaryProjection_piU (d : ApproximableMap U U) : IsFinitaryProjection (piU d) := by sorry
