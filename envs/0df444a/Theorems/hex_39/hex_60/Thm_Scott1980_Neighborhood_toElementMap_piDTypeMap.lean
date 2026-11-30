-- Prove2me | Theorems.hex_39.hex_60.Thm_Scott1980_Neighborhood_toElementMap_piDTypeMap
-- name    : Scott1980.Neighborhood.toElementMap_piDTypeMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:49:03.338381+00:00
-- url     : https://prove2.me/theorems/39600368-4c96-5945-810a-c82bfbca5944
-- title:
--   Neighborhood: to Element Map pi DType Map
-- statement:
--   The Neighborhood construction uses the to Element Map pi DType Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L660-L663
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L660-L663

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.toElementMap_piDTypeMap (d : ApproximableMap U U) (s : U.Element) :
    (piDTypeMap d).toElementMap s = jArrow.toElementMap (subU.toElementMap (d.toElementMap s)) := by sorry
