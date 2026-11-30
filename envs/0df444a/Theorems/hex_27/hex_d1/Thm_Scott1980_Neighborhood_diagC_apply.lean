-- Prove2me | Theorems.hex_27.hex_d1.Thm_Scott1980_Neighborhood_diagC_apply
-- name    : Scott1980.Neighborhood.diagC_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:57:33.774126+00:00
-- url     : https://prove2.me/theorems/27d16db9-b588-5236-9623-43d9e5092210
-- title:
--   Neighborhood: diag C apply
-- statement:
--   The Neighborhood construction uses the diag C apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Table55.lean#L88-L89
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Table55.lean#L88-L89

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*}
  {V : NeighborhoodSystem α} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.diagC_apply (x : V.Element) : (diagC V).toElementMap x = pair x x := by sorry
