-- Prove2me | Theorems.hex_0b.hex_7c.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_ofIso
-- name    : Scott1980.Neighborhood.ApproximableMap.toElementMap_ofIso
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:49:51.115425+00:00
-- url     : https://prove2.me/theorems/0b7c8f3d-6635-4ad3-845a-9a6693cfdee1
-- title:
--   Approximable Map: to Element Map of Iso
-- statement:
--   **Theorem 2.7 — the relation re-defines the function.** The elementwise map of `ofIso e` is `e`
--   itself: `(ofIso e)(x) = e(x)` for every `x`. The forward inclusion uses that `X ∈ x` implies
--   `↑X ⊑ x`, hence `e(↑X) ⊑ e(x)`; the reverse uses surjectivity of `e` (via `e.symm`) exactly as in
--   Scott's proof — one shows `x = e⁻¹((ofIso e)(x))` by antisymmetry.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Approximable.lean#L311-L331
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Approximable.lean#L311-L331

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic.Set
import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α β γ δ : Type*}
open Scott1980.Neighborhood.ApproximableMap
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.ApproximableMap.toElementMap_ofIso (e : V₀.Element ≃o V₁.Element) (x : V₀.Element) :
    (ofIso e).toElementMap x = e x := by sorry
