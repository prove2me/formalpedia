-- Prove2me | Theorems.hex_30.hex_71.Thm_Scott1980_Neighborhood_mem_interFrom
-- name    : Scott1980.Neighborhood.mem_interFrom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:07:28.934346+00:00
-- url     : https://prove2.me/theorems/3071cab0-be4a-5cea-85b1-8b69383c0b9c
-- title:
--   Neighborhood: mem inter From
-- statement:
--   The Neighborhood construction uses the mem inter From property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L237-L248
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L237-L248

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)
variable {V : NeighborhoodSystem α} (P : ComputablePresentation V)

theorem Scott1980.Neighborhood.mem_interFrom {A : Set α} {js : List ℕ} {z : α} :
    z ∈ interFrom P A js ↔ z ∈ A ∧ ∀ j ∈ js, z ∈ P.X j := by sorry
