-- Prove2me | Theorems.hex_10.hex_ef.Thm_Scott1980_Neighborhood_Exercise617Gen_embA_ne
-- name    : Scott1980.Neighborhood.Exercise617Gen.embA_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:12:03.855307+00:00
-- url     : https://prove2.me/theorems/10efae48-de7b-54d4-b804-e8c9a5162f8b
-- title:
--   Exercise617 Gen: emb A ne
-- statement:
--   The Exercise617 Gen construction uses the emb A ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise617Gen.lean#L806-L812
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise617Gen.lean#L806-L812

import Definitions.hex_5a.hex_f0.Def_Scott1980_Neighborhood_Exercise617
import Definitions.hex_63.hex_c6.Def_Scott1980_Neighborhood_Exercise617Gen
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise617Gen
set_option linter.unusedSectionVars false
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise510
variable {A : Type} [DecidableEq A]
variable {A : Type} [DecidableEq A] [Inhabited A]

theorem Scott1980.Neighborhood.Exercise617Gen.embA_ne {a a' : A} (h : a ≠ a') {X Y : Set (Strn A)} (hX : X.Nonempty) :
    embA a X ≠ embA a' Y := by sorry
