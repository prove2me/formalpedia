-- Prove2me | Theorems.hex_48.hex_4a.Thm_Scott1980_Neighborhood_fixC_apply
-- name    : Scott1980.Neighborhood.fixC_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:42:10.539919+00:00
-- url     : https://prove2.me/theorems/484ae795-2b97-5f72-8a5a-8117508a30f2
-- title:
--   Neighborhood: fix C apply
-- statement:
--   The Neighborhood construction uses the fix C apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Table55.lean#L242-L244
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Table55.lean#L242-L244

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*}
  {V : NeighborhoodSystem α} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.fixC_apply (φ : (funSpace V V).Element) :
    (fixC V).toElementMap φ = (toApproxMap φ).fixElement := by sorry
