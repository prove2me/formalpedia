-- Prove2me | Theorems.hex_03.hex_7f.Thm_Scott1980_Neighborhood_compC_eq_comp
-- name    : Scott1980.Neighborhood.compC_eq_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:41:13.562684+00:00
-- url     : https://prove2.me/theorems/037f7af9-611d-566d-bab9-c4793c42074e
-- title:
--   Neighborhood: comp C eq comp
-- statement:
--   `comp(g, f) = g ∘ f` (Scott's infix `g ∘ f`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Table55.lean#L189-L193
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Table55.lean#L189-L193

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*}
  {V : NeighborhoodSystem α} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.compC_eq_comp (φ : (funSpace V₁ V₂).Element) (ψ : (funSpace V₀ V₁).Element) :
    toApproxMap ((compC V₀ V₁ V₂).toElementMap (pair φ ψ)) = (toApproxMap φ).comp (toApproxMap ψ) := by sorry
