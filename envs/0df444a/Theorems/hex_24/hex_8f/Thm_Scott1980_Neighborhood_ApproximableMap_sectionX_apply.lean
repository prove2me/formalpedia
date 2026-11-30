-- Prove2me | Theorems.hex_24.hex_8f.Thm_Scott1980_Neighborhood_ApproximableMap_sectionX_apply
-- name    : Scott1980.Neighborhood.ApproximableMap.sectionX_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:02:25.199724+00:00
-- url     : https://prove2.me/theorems/248fb58f-4279-54ac-a73d-f8cc6662b6c8
-- title:
--   Approximable Map: section X apply
-- statement:
--   The Approximable Map construction uses the section X apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition53.lean#L49-L51
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition53.lean#L49-L51

import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_0e.hex_ef.Def_Scott1980_Neighborhood_Proposition53
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.ApproximableMap.sectionX_apply (τ : ApproximableMap (prod V₀ V₁) V₀) (y : V₁.Element) (x : V₀.Element) :
    (sectionX τ y).toElementMap x = τ.toElementMap (pair x y) := by sorry
