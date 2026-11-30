-- Prove2me | Theorems.hex_0f.hex_5a.Thm_Scott1980_Neighborhood_toElementMap_compApp
-- name    : Scott1980.Neighborhood.toElementMap_compApp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:41:19.860073+00:00
-- url     : https://prove2.me/theorems/0f5a4c77-557f-5576-befc-2941d1ba1018
-- title:
--   Neighborhood: to Element Map comp App
-- statement:
--   `compApp(⟨⟨g, f⟩, x⟩) = g(f(x))`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise322.lean#L51-L57
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise322.lean#L51-L57

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_25.hex_7f.Def_Scott1980_Neighborhood_Exercise322
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.toElementMap_compApp (Gφ : (funSpace V₁ V₂).Element) (Fφ : (funSpace V₀ V₁).Element)
    (x : V₀.Element) :
    (compApp V₀ V₁ V₂).toElementMap (pair (pair Gφ Fφ) x)
      = (toApproxMap Gφ).toElementMap ((toApproxMap Fφ).toElementMap x) := by sorry
