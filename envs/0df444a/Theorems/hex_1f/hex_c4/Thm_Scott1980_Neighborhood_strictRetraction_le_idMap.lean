-- Prove2me | Theorems.hex_1f.hex_c4.Thm_Scott1980_Neighborhood_strictRetraction_le_idMap
-- name    : Scott1980.Neighborhood.strictRetraction_le_idMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:24:40.722758+00:00
-- url     : https://prove2.me/theorems/1fc4db4b-9ad2-56d3-9fc4-a2c9b4a4c347
-- title:
--   Neighborhood: strict Retraction le id Map
-- statement:
--   The Neighborhood construction uses the strict Retraction le id Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example84b.lean#L395-L409
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example84b.lean#L395-L409

import Definitions.hex_f1.hex_29.Def_Scott1980_Neighborhood_Example84
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_4a.hex_ac.Def_Scott1980_Neighborhood_Example84b
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ApproximableMap₂
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.strictRetraction_le_idMap : strictRetraction (D := D) (E := E) ≤ idMap (funSpace D E) := by sorry
