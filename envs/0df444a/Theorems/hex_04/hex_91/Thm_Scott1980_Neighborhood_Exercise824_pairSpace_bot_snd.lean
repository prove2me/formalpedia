-- Prove2me | Theorems.hex_04.hex_91.Thm_Scott1980_Neighborhood_Exercise824_pairSpace_bot_snd
-- name    : Scott1980.Neighborhood.Exercise824.pairSpace_bot_snd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:07:32.326237+00:00
-- url     : https://prove2.me/theorems/0491ffb3-91e3-5b6e-a4b9-8a09e5dc7f00
-- title:
--   Exercise824: pair Space bot snd
-- statement:
--   The Exercise824 construction uses the pair Space bot snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise824.lean#L173-L174
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise824.lean#L173-L174

import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Definitions.hex_94.hex_3a.Def_Scott1980_Neighborhood_Exercise824
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6 Exercise823
open Scott1980.Neighborhood.Exercise824
variable {α : Type} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.Exercise824.pairSpace_bot_snd : ((PairSpace (E := E)).bot).snd = (funSpace E E).bot := by sorry
