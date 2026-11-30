-- Prove2me | Theorems.hex_26.hex_d2.Thm_Scott1980_Neighborhood_Theorem51_tuple_apply
-- name    : Scott1980.Neighborhood.Theorem51.tuple_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:44:00.412749+00:00
-- url     : https://prove2.me/theorems/26d2af0d-9870-5265-80f6-81140e7a9591
-- title:
--   Theorem51: tuple apply
-- statement:
--   **Theorem 5.1, tuple case (Scott 1981, PRG-19).** If `⟦σ₀⟧, ⟦σ₁⟧` are approximable, so is the
--   tuple `⟨⟦σ₀⟧, ⟦σ₁⟧⟩ = paired`, with value `⟨σ₀(w), σ₁(w)⟩`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem51.lean#L69-L71
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem51.lean#L69-L71

import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_87.hex_3e.Def_Scott1980_Neighborhood_Theorem51
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ δ : Type*}
  {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}
  {V₃ : NeighborhoodSystem δ}
open Scott1980.Neighborhood.Theorem51

theorem Scott1980.Neighborhood.Theorem51.tuple_apply (f : ApproximableMap V₂ V₀) (g : ApproximableMap V₂ V₁) (w : V₂.Element) :
    (paired f g).toElementMap w = pair (f.toElementMap w) (g.toElementMap w) := by sorry
