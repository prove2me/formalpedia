-- Prove2me | Theorems.hex_47.hex_ad.Thm_Scott1980_Neighborhood_isRetraction_smashRetraction
-- name    : Scott1980.Neighborhood.isRetraction_smashRetraction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:39:41.492286+00:00
-- url     : https://prove2.me/theorems/47ad0315-a028-59c6-be76-3d15922695d4
-- title:
--   Neighborhood: is Retraction smash Retraction
-- statement:
--   The Neighborhood construction uses the is Retraction smash Retraction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example84b.lean#L180-L190
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example84b.lean#L180-L190

import Definitions.hex_f1.hex_29.Def_Scott1980_Neighborhood_Example84
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_4a.hex_ac.Def_Scott1980_Neighborhood_Example84b
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ApproximableMap₂
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.isRetraction_smashRetraction : IsRetraction (smashRetraction (D := D) (E := E)) := by sorry
