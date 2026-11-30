-- Prove2me | Theorems.hex_33.hex_1d.Thm_Scott1980_Neighborhood_Exercise511_diag_rec
-- name    : Scott1980.Neighborhood.Exercise511.diag_rec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:33:12.448138+00:00
-- url     : https://prove2.me/theorems/331d51e7-157b-5185-a6bb-ba1d287ab639
-- title:
--   Exercise511: diag rec
-- statement:
--   **Exercise 5.11 (Scott 1981, PRG-19).** The recursion `diag(x) = push(x, diag(x))`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise511.lean#L121-L130
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise511.lean#L121-L130

import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_c6.hex_18.Def_Scott1980_Neighborhood_Exercise511
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise511
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.Exercise511.diag_rec (x : V.Element) :
    (diag V).toElementMap x =
      (push V).toElementMap (pair x ((diag V).toElementMap x)) := by sorry
