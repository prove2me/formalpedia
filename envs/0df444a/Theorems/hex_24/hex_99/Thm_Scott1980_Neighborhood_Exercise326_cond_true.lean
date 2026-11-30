-- Prove2me | Theorems.hex_24.hex_99.Thm_Scott1980_Neighborhood_Exercise326_cond_true
-- name    : Scott1980.Neighborhood.Exercise326.cond_true
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:53:38.133171+00:00
-- url     : https://prove2.me/theorems/24991e60-029c-5e24-bada-2c302846d856
-- title:
--   Exercise326: cond true
-- statement:
--   **Exercise 3.26(i) (Scott 1981, PRG-19).** `cond(true, x, y) = x`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise326.lean#L222-L243
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise326.lean#L222-L243

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise326
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α : Type*}
variable (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.Exercise326.cond_true (x y : V.Element) :
    (cond V).toElementMap (pair Example23.trueElt (pair x y)) = x := by sorry
