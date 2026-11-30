-- Prove2me | Theorems.hex_1e.hex_6b.Thm_P2M_Scott1980_Neighborhood_which_inMap__le_trueElt_cf00847ba839
-- name    : P2M_Scott1980_Neighborhood_which_inMap__le_trueElt_cf00847ba839
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:50:56.610131+00:00
-- url     : https://prove2.me/theorems/1e6b91ae-8f9a-466d-ab0a-424c9f416796
-- title:
--   P2 M Scott1980 Neighborhood which in Map  le true Elt cf00847ba839: P2 M Scott1980 Neighborhood which in Map  le true Elt cf00847ba839
-- statement:
--   `which(in₀ x) ≤ true`: a left-injected element's tag never reaches `false`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise819.lean#L214-L227
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise819.lean#L214-L227

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_2c.hex_60.Def_Scott1980_Neighborhood_Exercise326Sum
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_93.hex_b7.Def_Scott1980_Neighborhood_Exercise819
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
universe u
variable {α β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable {h₀ : ∀ X, V₀.mem X → X.Nonempty} {h₁ : ∀ Y, V₁.mem Y → Y.Nonempty}

theorem P2M_Scott1980_Neighborhood_which_inMap__le_trueElt_cf00847ba839 (x : V₀.Element) :
    (whichMap V₀ V₁ h₀ h₁).toElementMap ((inMap₀ (h₀ := h₀) (h₁ := h₁)).toElementMap x)
      ≤ Example23.trueElt := by sorry

alias «Scott1980».«Neighborhood».«which_inMap₀_le_trueElt» := P2M_Scott1980_Neighborhood_which_inMap__le_trueElt_cf00847ba839
