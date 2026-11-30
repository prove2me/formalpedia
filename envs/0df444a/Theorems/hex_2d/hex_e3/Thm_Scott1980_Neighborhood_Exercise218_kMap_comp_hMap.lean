-- Prove2me | Theorems.hex_2d.hex_e3.Thm_Scott1980_Neighborhood_Exercise218_kMap_comp_hMap
-- name    : Scott1980.Neighborhood.Exercise218.kMap_comp_hMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:29:29.562134+00:00
-- url     : https://prove2.me/theorems/2de3e12e-9bab-58b9-b4bb-8018f0cf4365
-- title:
--   Exercise218: k Map comp h Map
-- statement:
--   **Exercise 2.18 — `k ∘ h = I_𝔹`.** The composite recovers the identity: reading `kOut (hOut σ) = σ`
--   through the cone relations.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise218.lean#L178-L193
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise218.lean#L178-L193

import Definitions.hex_4a.hex_1c.Def_Scott1980_Neighborhood_Example24
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_0c.hex_f5.Def_Scott1980_Neighborhood_Exercise218
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise218
open Scott1980.Neighborhood NeighborhoodSystem ExampleB ApproximableMap

theorem Scott1980.Neighborhood.Exercise218.kMap_comp_hMap : kMap.comp hMap = idMap B := by sorry
