-- Prove2me | Theorems.hex_00.hex_20.Thm_Scott1980_Neighborhood_Exercise516_negMap_negMap
-- name    : Scott1980.Neighborhood.Exercise516.negMap_negMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:41:29.245134+00:00
-- url     : https://prove2.me/theorems/00200cd8-fc2a-5b93-a468-c6cdb729ddf5
-- title:
--   Exercise516: neg Map neg Map
-- statement:
--   **Exercise 5.16 (Scott 1981, PRG-19).** `neg(neg(x)) = x` for all `x ∈ |C|`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516.lean#L220-L222
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516.lean#L220-L222

import Definitions.hex_31.hex_25.Def_Scott1980_Neighborhood_Exercise419
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419
variable {β : Type*}

theorem Scott1980.Neighborhood.Exercise516.negMap_negMap (x : C.Element) : negMap.toElementMap (negMap.toElementMap x) = x := by sorry
