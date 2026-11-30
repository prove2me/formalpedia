-- Prove2me | Theorems.hex_3d.hex_d8.Thm_Scott1980_Neighborhood_Exercise218_toElementMap_kMap_cone
-- name    : Scott1980.Neighborhood.Exercise218.toElementMap_kMap_cone
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:37:31.27513+00:00
-- url     : https://prove2.me/theorems/3dd87751-a47d-5fb0-9f11-3f9e8bd1847b
-- title:
--   Exercise218: to Element Map k Map cone
-- statement:
--   The elementwise value of `kMap` on the finite element `↑(σΣ*)` is `↑((kOut σ)Σ*)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise218.lean#L161-L172
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise218.lean#L161-L172

import Definitions.hex_4a.hex_1c.Def_Scott1980_Neighborhood_Example24
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_0c.hex_f5.Def_Scott1980_Neighborhood_Exercise218
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise218
open Scott1980.Neighborhood NeighborhoodSystem ExampleB ApproximableMap

theorem Scott1980.Neighborhood.Exercise218.toElementMap_kMap_cone (σ : Str) :
    kMap.toElementMap (B.principal (memB_cone σ)) = B.principal (memB_cone (kOut σ)) := by sorry
