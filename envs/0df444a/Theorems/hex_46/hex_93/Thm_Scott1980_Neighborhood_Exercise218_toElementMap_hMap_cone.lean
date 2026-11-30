-- Prove2me | Theorems.hex_46.hex_93.Thm_Scott1980_Neighborhood_Exercise218_toElementMap_hMap_cone
-- name    : Scott1980.Neighborhood.Exercise218.toElementMap_hMap_cone
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:29:02.934163+00:00
-- url     : https://prove2.me/theorems/46930223-621d-5f88-b381-96f62a7c357b
-- title:
--   Exercise218: to Element Map h Map cone
-- statement:
--   The elementwise value of `hMap` on the finite element `↑(σΣ*)` is `↑((hOut σ)Σ*)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise218.lean#L147-L158
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise218.lean#L147-L158

import Definitions.hex_4a.hex_1c.Def_Scott1980_Neighborhood_Example24
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_0c.hex_f5.Def_Scott1980_Neighborhood_Exercise218
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise218
open Scott1980.Neighborhood NeighborhoodSystem ExampleB ApproximableMap

theorem Scott1980.Neighborhood.Exercise218.toElementMap_hMap_cone (σ : Str) :
    hMap.toElementMap (B.principal (memB_cone σ)) = B.principal (memB_cone (hOut σ)) := by sorry
