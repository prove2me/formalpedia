-- Prove2me | Theorems.hex_43.hex_c8.Thm_Scott1980_Neighborhood_ApproximableMap_comp_assoc
-- name    : Scott1980.Neighborhood.ApproximableMap.comp_assoc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:04:23.941595+00:00
-- url     : https://prove2.me/theorems/43c8783b-05b1-566a-bba1-25ae2bbb2139
-- title:
--   Approximable Map: comp assoc
-- statement:
--   **Theorem 2.5 — associativity.** `h ∘ (g ∘ f) = (h ∘ g) ∘ f`. Pure reassociation of the
--   existential witnesses.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Approximable.lean#L248-L257
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Approximable.lean#L248-L257

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic.Set
import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α β γ δ : Type*}
open Scott1980.Neighborhood.ApproximableMap
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.ApproximableMap.comp_assoc {V₃ : NeighborhoodSystem δ} (h : ApproximableMap V₂ V₃)
    (g : ApproximableMap V₁ V₂) (f : ApproximableMap V₀ V₁) :
    (h.comp g).comp f = h.comp (g.comp f) := by sorry
