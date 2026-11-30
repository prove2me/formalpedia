-- Prove2me | Theorems.hex_3e.hex_67.Thm_P2M_Scott1980_Neighborhood_which_inMap__le_falseElt_f22303f6413d
-- name    : P2M_Scott1980_Neighborhood_which_inMap__le_falseElt_f22303f6413d
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:49:47.563627+00:00
-- url     : https://prove2.me/theorems/3e6715aa-b355-5fe2-b62d-c52e13bad1a7
-- title:
--   P2 M Scott1980 Neighborhood which in Map  le false Elt f22303f6413d: P2 M Scott1980 Neighborhood which in Map  le false Elt f22303f6413d
-- statement:
--   `which(in₁ y) ≤ false`: a right-injected element's tag never reaches `true`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise819.lean#L257-L270
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise819.lean#L257-L270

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

theorem P2M_Scott1980_Neighborhood_which_inMap__le_falseElt_f22303f6413d (y : V₁.Element) :
    (whichMap V₀ V₁ h₀ h₁).toElementMap ((inMap₁ (h₀ := h₀) (h₁ := h₁)).toElementMap y)
      ≤ Example23.falseElt := by sorry

alias «Scott1980».«Neighborhood».«which_inMap₁_le_falseElt» := P2M_Scott1980_Neighborhood_which_inMap__le_falseElt_f22303f6413d
