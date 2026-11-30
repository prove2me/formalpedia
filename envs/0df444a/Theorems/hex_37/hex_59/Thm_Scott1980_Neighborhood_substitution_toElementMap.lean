-- Prove2me | Theorems.hex_37.hex_59.Thm_Scott1980_Neighborhood_substitution_toElementMap
-- name    : Scott1980.Neighborhood.substitution_toElementMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:45:16.640478+00:00
-- url     : https://prove2.me/theorems/37595aa9-c221-57df-b66e-8345ef826738
-- title:
--   Neighborhood: substitution to Element Map
-- statement:
--   **Proposition 3.7 (Scott 1981, PRG-19).** Multivariate approximable functions are closed under
--   substitution: substituting approximable maps `a, b : 𝒟₃ → 𝒟ᵢ` into a two-variable approximable map
--   `F : 𝒟₀ × 𝒟₁ → 𝒟₂` yields the approximable map `F ∘ ⟨a, b⟩`, whose value is `F(a(w), b(w))`. The
--   building blocks are exactly Definition 3.3's `paired` and Theorem 2.5's `comp`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Product.lean#L570-L574
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Product.lean#L570-L574

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α β γ δ : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable {V₂ : NeighborhoodSystem γ}
open ApproximableMap
variable {V₃ : NeighborhoodSystem δ}

theorem Scott1980.Neighborhood.substitution_toElementMap (F : ApproximableMap (prod V₀ V₁) V₂)
    (a : ApproximableMap V₃ V₀) (b : ApproximableMap V₃ V₁) (w : V₃.Element) :
    (F.comp (paired a b)).toElementMap w
      = (toMap₂ F).toElementMap₂ (a.toElementMap w) (b.toElementMap w) := by sorry
