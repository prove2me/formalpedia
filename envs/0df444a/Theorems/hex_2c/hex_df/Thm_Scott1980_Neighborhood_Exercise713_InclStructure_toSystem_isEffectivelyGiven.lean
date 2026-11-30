-- Prove2me | Theorems.hex_2c.hex_df.Thm_Scott1980_Neighborhood_Exercise713_InclStructure_toSystem_isEffectivelyGiven
-- name    : Scott1980.Neighborhood.Exercise713.InclStructure.toSystem_isEffectivelyGiven
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:07:01.867681+00:00
-- url     : https://prove2.me/theorems/2cdfaa15-3dfb-41de-825a-3a875e4d4b3a
-- title:
--   Incl Structure: to System is Effectively Given
-- statement:
--   **Exercise 7.13 (⇐).** The hint system is effectively given.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise713.lean#L207-L207
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise713.lean#L207-L207

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_ab.hex_1b.Def_Scott1980_Neighborhood_Exercise713
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise713
open NeighborhoodSystem Domain.Recursive
open Scott1980.Neighborhood.Exercise713.InclStructure
variable (I : InclStructure)

theorem Scott1980.Neighborhood.Exercise713.InclStructure.toSystem_isEffectivelyGiven : I.toSystem.IsEffectivelyGiven := by sorry
