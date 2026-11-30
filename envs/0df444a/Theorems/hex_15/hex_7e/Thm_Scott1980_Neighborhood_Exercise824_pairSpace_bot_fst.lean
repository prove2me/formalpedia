-- Prove2me | Theorems.hex_15.hex_7e.Thm_Scott1980_Neighborhood_Exercise824_pairSpace_bot_fst
-- name    : Scott1980.Neighborhood.Exercise824.pairSpace_bot_fst
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:07:31.201343+00:00
-- url     : https://prove2.me/theorems/157e9fa7-f520-52fa-bf4d-b02e60982655
-- title:
--   Exercise824: pair Space bot fst
-- statement:
--   The Exercise824 construction uses the pair Space bot fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise824.lean#L170-L171
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise824.lean#L170-L171

import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Definitions.hex_94.hex_3a.Def_Scott1980_Neighborhood_Exercise824
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6 Exercise823
open Scott1980.Neighborhood.Exercise824
variable {α : Type} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.Exercise824.pairSpace_bot_fst : ((PairSpace (E := E)).bot).fst = (funSpace E E).bot := by sorry
