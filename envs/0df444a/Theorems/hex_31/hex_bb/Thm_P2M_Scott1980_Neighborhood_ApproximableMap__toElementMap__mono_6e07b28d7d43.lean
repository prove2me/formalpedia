-- Prove2me | Theorems.hex_31.hex_bb.Thm_P2M_Scott1980_Neighborhood_ApproximableMap__toElementMap__mono_6e07b28d7d43
-- name    : P2M_Scott1980_Neighborhood_ApproximableMap__toElementMap__mono_6e07b28d7d43
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:34.574107+00:00
-- url     : https://prove2.me/theorems/31bb36be-2a05-44b3-9452-a4ec3f54ea58
-- title:
--   P2 M Scott1980 Neighborhood Approximable Map  to Element Map  mono 6e07b28d7d43: P2 M Scott1980 Neighborhood Approximable Map  to Element Map  mono 6e07b28d7d43
-- statement:
--   **Exercise 2.19 (monotonicity).** The two-variable elementwise map is monotone in each argument
--   jointly: `x ⊑ x'`, `y ⊑ y'` imply `f(x, y) ⊑ f(x', y')`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/ApproximableExercises.lean#L292-L295
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/ApproximableExercises.lean#L292-L295

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Mathlib.Data.Set.Image
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α β γ : Type*}
open Scott1980.Neighborhood.ApproximableMap₂
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}

theorem P2M_Scott1980_Neighborhood_ApproximableMap__toElementMap__mono_6e07b28d7d43 (f : ApproximableMap₂ V₀ V₁ V₂) {x x' : V₀.Element} {y y' : V₁.Element}
    (hx : x ≤ x') (hy : y ≤ y') : f.toElementMap₂ x y ≤ f.toElementMap₂ x' y' := by sorry

alias «Scott1980».«Neighborhood».«ApproximableMap₂».«toElementMap₂_mono» := P2M_Scott1980_Neighborhood_ApproximableMap__toElementMap__mono_6e07b28d7d43
