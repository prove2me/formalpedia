-- Prove2me | Theorems.hex_06.hex_ce.Thm_Scott1980_Neighborhood_Exercise511_component_tail
-- name    : Scott1980.Neighborhood.Exercise511.component_tail
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:01:26.666584+00:00
-- url     : https://prove2.me/theorems/06ce8532-bac2-480a-88d0-bd0178b552fa
-- title:
--   Exercise511: component tail
-- statement:
--   `(tail z)ₙ = zₙ₊₁`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise511.lean#L94-L96
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise511.lean#L94-L96

import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_c6.hex_18.Def_Scott1980_Neighborhood_Exercise511
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise511
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.Exercise511.component_tail (z : (iterSys V).Element) (n : ℕ) :
    component ((tail V).toElementMap z) n = component z (n + 1) := by sorry
