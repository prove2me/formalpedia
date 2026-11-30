-- Prove2me | Theorems.hex_05.hex_dd.Thm_Scott1980_Neighborhood_D_X_inter_eq
-- name    : Scott1980.Neighborhood.D_X_inter_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:14:15.2167+00:00
-- url     : https://prove2.me/theorems/05ddf051-9d60-50f8-b885-75246a448f5a
-- title:
--   Neighborhood: D X inter eq
-- statement:
--   The Neighborhood construction uses the D X inter eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88l.lean#L177-L187
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88l.lean#L177-L187

import Definitions.hex_ad.hex_77.Def_Scott1980_Neighborhood_Theorem88k
import Definitions.hex_24.hex_64.Def_Scott1980_Neighborhood_Theorem88l
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α} (P : ComputablePresentation V)
  (qChar cons : ℕ → ℕ)
variable {P qChar cons}
variable (P qChar cons)
variable {P qChar cons}

theorem Scott1980.Neighborhood.D_X_inter_eq (c₁ c₂ : ℕ) :
    D_X P qChar cons (D_inter c₁ c₂) =
      P.X ((decodeList c₂).foldl (myStep P qChar cons) (myFoldCode P qChar cons c₁)) := by sorry
