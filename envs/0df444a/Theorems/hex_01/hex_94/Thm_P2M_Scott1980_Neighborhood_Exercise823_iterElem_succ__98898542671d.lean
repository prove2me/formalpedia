-- Prove2me | Theorems.hex_01.hex_94.Thm_P2M_Scott1980_Neighborhood_Exercise823_iterElem_succ__98898542671d
-- name    : P2M_Scott1980_Neighborhood_Exercise823_iterElem_succ__98898542671d
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:07:13.012146+00:00
-- url     : https://prove2.me/theorems/0194670d-4dc3-5fc7-b1bf-3966842c24c4
-- title:
--   P2 M Scott1980 Neighborhood Exercise823 iter Elem succ  98898542671d: P2 M Scott1980 Neighborhood Exercise823 iter Elem succ  98898542671d
-- statement:
--   The P2 M Scott1980 Neighborhood Exercise823 iter Elem succ  98898542671d construction uses the P2 M Scott1980 Neighborhood Exercise823 iter Elem succ  98898542671d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise823.lean#L202-L206
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise823.lean#L202-L206

import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_51.hex_9e.Def_Scott1980_Neighborhood_Exercise816
import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6
open Scott1980.Neighborhood.Exercise823
variable {α : Type} {E : NeighborhoodSystem α}

theorem P2M_Scott1980_Neighborhood_Exercise823_iterElem_succ__98898542671d (t : ApproximableMap (funSpace E E) (funSpace E E)) (n : ℕ) :
    t.iterElem (n + 1) = t.toElementMap (t.iterElem n) := by sorry

alias «Scott1980».«Neighborhood».«Exercise823».«iterElem_succ'» := P2M_Scott1980_Neighborhood_Exercise823_iterElem_succ__98898542671d
