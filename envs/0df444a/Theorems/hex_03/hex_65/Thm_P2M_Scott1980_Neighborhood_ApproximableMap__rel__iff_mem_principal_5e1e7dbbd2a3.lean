-- Prove2me | Theorems.hex_03.hex_65.Thm_P2M_Scott1980_Neighborhood_ApproximableMap__rel__iff_mem_principal_5e1e7dbbd2a3
-- name    : P2M_Scott1980_Neighborhood_ApproximableMap__rel__iff_mem_principal_5e1e7dbbd2a3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:16.427284+00:00
-- url     : https://prove2.me/theorems/0365dabf-cb5e-50f9-bd0c-a2ae88591ff7
-- title:
--   P2 M Scott1980 Neighborhood Approximable Map  rel  iff mem principal 5e1e7dbbd2a3: P2 M Scott1980 Neighborhood Approximable Map  rel  iff mem principal 5e1e7dbbd2a3
-- statement:
--   **Exercise 2.19 (recovery of the relation).** `X, Y f Z ↔ Z ∈ f(↑X, ↑Y)`, the two-variable
--   analogue of Proposition 2.2(ii).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/ApproximableExercises.lean#L281-L288
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/ApproximableExercises.lean#L281-L288

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Mathlib.Data.Set.Image
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α β γ : Type*}
open Scott1980.Neighborhood.ApproximableMap₂
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}

theorem P2M_Scott1980_Neighborhood_ApproximableMap__rel__iff_mem_principal_5e1e7dbbd2a3 (f : ApproximableMap₂ V₀ V₁ V₂) {X : Set α} (hX : V₀.mem X)
    {Y : Set β} (hY : V₁.mem Y) {Z : Set γ} :
    f.rel X Y Z ↔ (f.toElementMap₂ (V₀.principal hX) (V₁.principal hY)).mem Z := by sorry

alias «Scott1980».«Neighborhood».«ApproximableMap₂».«rel₂_iff_mem_principal» := P2M_Scott1980_Neighborhood_ApproximableMap__rel__iff_mem_principal_5e1e7dbbd2a3
