-- Prove2me | Theorems.hex_32.hex_12.Thm_Scott1980_Neighborhood_rel_ofIso_iff
-- name    : Scott1980.Neighborhood.rel_ofIso_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:51:37.502135+00:00
-- url     : https://prove2.me/theorems/32129d9f-399b-5c38-b15f-a6a42978735d
-- title:
--   Neighborhood: rel of Iso iff
-- statement:
--   **Exercise 2.14 — the approximable mapping of `e` is `φ(X) ⊆ Y`.** For `X ∈ 𝒟₀`,
--   `(ofIso e).rel X Y ↔ Y ∈ 𝒟₁ ∧ φ(X) ⊆ Y`. (Immediate from `phi_spec` and `mem_principal`.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise214.lean#L60-L70
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise214.lean#L60-L70

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_e3.hex_93.Def_Scott1980_Neighborhood_Exercise214
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.rel_ofIso_iff (e : V₀.Element ≃o V₁.Element) {X : Set α} (hX : V₀.mem X) {Y : Set β} :
    (ofIso e).rel X Y ↔ V₁.mem Y ∧ phi e hX ⊆ Y := by sorry
