-- Prove2me | Theorems.hex_41.hex_72.Thm_Scott1980_Neighborhood_ApproximableMap_eq_of_toElementMap_principal
-- name    : Scott1980.Neighborhood.ApproximableMap.eq_of_toElementMap_principal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:28:27.861542+00:00
-- url     : https://prove2.me/theorems/4172cce1-e3f0-558e-aacb-e084df8c6165
-- title:
--   Approximable Map: eq of to Element Map principal
-- statement:
--   **Exercise 2.8 (uniqueness).** An approximable mapping is *uniquely determined by its elementwise
--   effect on finite elements*: if `f(↑X) = g(↑X)` for every neighbourhood `X`, then `f = g`. (Off `𝒟₀`
--   both relations are empty; on `𝒟₀` use `rel_iff_mem_principal`.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/ApproximableExercises.lean#L82-L91
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/ApproximableExercises.lean#L82-L91

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Mathlib.Data.Set.Image
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α β γ : Type*}
open Scott1980.Neighborhood.ApproximableMap
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.ApproximableMap.eq_of_toElementMap_principal {f g : ApproximableMap V₀ V₁}
    (h : ∀ (X : Set α) (hX : V₀.mem X),
      f.toElementMap (V₀.principal hX) = g.toElementMap (V₀.principal hX)) : f = g := by sorry
