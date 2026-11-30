-- Prove2me | Theorems.hex_08.hex_cd.Thm_Scott1980_Neighborhood_toApproxMap_compMap
-- name    : Scott1980.Neighborhood.toApproxMap_compMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:16:58.062276+00:00
-- url     : https://prove2.me/theorems/08cd4e60-aecd-53f8-b749-fbd88347b770
-- title:
--   Neighborhood: to Approx Map comp Map
-- statement:
--   **Exercise 3.22 (Scott 1981, PRG-19).** The relational form `comp(g, f) = g ∘ f`: the value of
--   `comp` at `⟨g, f⟩`, read back as an approximable map, is the composition of the approximable maps.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise322.lean#L75-L80
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise322.lean#L75-L80

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_25.hex_7f.Def_Scott1980_Neighborhood_Exercise322
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.toApproxMap_compMap (Gφ : (funSpace V₁ V₂).Element) (Fφ : (funSpace V₀ V₁).Element) :
    toApproxMap ((compMap V₀ V₁ V₂).toElementMap (pair Gφ Fφ))
      = (toApproxMap Gφ).comp (toApproxMap Fφ) := by sorry
