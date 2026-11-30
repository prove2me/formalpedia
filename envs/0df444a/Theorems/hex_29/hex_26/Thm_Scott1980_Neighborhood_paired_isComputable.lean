-- Prove2me | Theorems.hex_29.hex_26.Thm_Scott1980_Neighborhood_paired_isComputable
-- name    : Scott1980.Neighborhood.paired_isComputable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:54:57.456407+00:00
-- url     : https://prove2.me/theorems/292669fc-5859-5619-86c8-e4657e6dfdcb
-- title:
--   Neighborhood: paired is Computable
-- statement:
--   **Theorem 7.4 (Scott 1981, PRG-19) — the paired map `⟨f, g⟩` is computable.** `Zₙ ⟨f, g⟩ (X⁰_k ∪
--   X¹_l) ↔ Zₙ f X⁰_k ∧ Zₙ g X¹_l`, the conjunction of two r.e. relations.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem74.lean#L170-L185
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem74.lean#L170-L185

import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_e9.hex_26.Def_Scott1980_Neighborhood_Exercise319
import Definitions.hex_42.hex_a7.Def_Scott1980_Neighborhood_Exercise319Sum
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ α' β' : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.paired_isComputable {V₂ : NeighborhoodSystem γ}
    {P₂ : ComputablePresentation V₂} {P₀ : ComputablePresentation V₀}
    {P₁ : ComputablePresentation V₁} {a : ApproximableMap V₂ V₀} {b : ApproximableMap V₂ V₁}
    (ha : IsComputableMap P₂ P₀ a) (hb : IsComputableMap P₂ P₁ b) :
    IsComputableMap P₂ (prodPresentation P₀ P₁) (paired a b) := by sorry
