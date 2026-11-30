-- Prove2me | Theorems.hex_34.hex_d9.Thm_Scott1980_Neighborhood_Exercise512_whileMap_false
-- name    : Scott1980.Neighborhood.Exercise512.whileMap_false
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:32:29.824748+00:00
-- url     : https://prove2.me/theorems/34d992d1-7d5b-5257-8a12-fa9c9b2a9cb8
-- title:
--   Exercise512: while Map false
-- statement:
--   If the test fails (`p(x) = false`), the loop exits: `w(x) = x`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise512.lean#L116-L118
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise512.lean#L116-L118

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_13.hex_d5.Def_Scott1980_Neighborhood_Exercise512
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise512
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
open Scott1980.Neighborhood.Exercise326 (cond TD)
variable {α : Type*} (V : NeighborhoodSystem α)
  (p : ApproximableMap V TD) (f : ApproximableMap V V)

theorem Scott1980.Neighborhood.Exercise512.whileMap_false {x : V.Element} (hx : p.toElementMap x = Example23.falseElt) :
    (whileMap V p f).toElementMap x = x := by sorry
