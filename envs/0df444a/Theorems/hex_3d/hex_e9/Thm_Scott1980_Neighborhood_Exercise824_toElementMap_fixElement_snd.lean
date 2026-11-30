-- Prove2me | Theorems.hex_3d.hex_e9.Thm_Scott1980_Neighborhood_Exercise824_toElementMap_fixElement_snd
-- name    : Scott1980.Neighborhood.Exercise824.toElementMap_fixElement_snd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:08:27.96707+00:00
-- url     : https://prove2.me/theorems/3de9cd6e-cd19-500a-823f-df70b890ec27
-- title:
--   Exercise824: to Element Map fix Element snd
-- statement:
--   The Exercise824 construction uses the to Element Map fix Element snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise824.lean#L334-L340
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise824.lean#L334-L340

import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Definitions.hex_94.hex_3a.Def_Scott1980_Neighborhood_Exercise824
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6 Exercise823
open Scott1980.Neighborhood.Exercise824
variable {α : Type} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.Exercise824.toElementMap_fixElement_snd (s t : ApproximableMap (PairSpace (E := E)) (funSpace E E)) :
    t.toElementMap (paired s t).fixElement = (paired s t).fixElement.snd := by sorry
