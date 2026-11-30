-- Prove2me | Theorems.hex_2d.hex_95.Thm_Scott1980_Neighborhood_sum_isEffectivelyGiven
-- name    : Scott1980.Neighborhood.sum_isEffectivelyGiven
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:09:19.80027+00:00
-- url     : https://prove2.me/theorems/2d9504b5-cb86-5eb1-854f-6707862a8337
-- title:
--   Neighborhood: sum is Effectively Given
-- statement:
--   **Theorem 7.4 (Scott 1981, PRG-19).** The sum of effectively given domains is effectively given.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem74.lean#L720-L723
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem74.lean#L720-L723

import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_e9.hex_26.Def_Scott1980_Neighborhood_Exercise319
import Definitions.hex_42.hex_a7.Def_Scott1980_Neighborhood_Exercise319Sum
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ α' β' : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable {h₀ : ∀ X, V₀.mem X → X.Nonempty} {h₁ : ∀ Y, V₁.mem Y → Y.Nonempty}
variable {P₀ : ComputablePresentation V₀} {P₁ : ComputablePresentation V₁}
include h₀ h₁

theorem Scott1980.Neighborhood.sum_isEffectivelyGiven (g₀ : V₀.IsEffectivelyGiven) (g₁ : V₁.IsEffectivelyGiven) :
    (sum V₀ V₁ h₀ h₁).IsEffectivelyGiven := by sorry
