-- Prove2me | Theorems.hex_2e.hex_57.Thm_Scott1980_Neighborhood_transfer_double_subset_iff
-- name    : Scott1980.Neighborhood.transfer_double_subset_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:30:11.472545+00:00
-- url     : https://prove2.me/theorems/2e574d68-1afd-5418-b487-b0b98371776a
-- title:
--   Neighborhood: transfer double subset iff
-- statement:
--   Three-term subset transfer: `X i ∩ X j ⊆ X k` (restricted to `Δ`) iff `Y i ∩ Y j ⊆ Y k`
--   (restricted to `U.master`). Combined with two applications of `transfer_subset_iff` (in the
--   `m ⊆ i`/`m ⊆ j` direction), this lets an *equation* `X i ∩ X j = X k` on the `D`-side transfer to
--   the equation `Y i ∩ Y j = Y k` on the `U`-side, and conversely — exactly the fact needed to move
--   `D`'s own `inter_mem` witnessed-consistency structure across the `Xᵢ ↦ Yᵢ` correspondence.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L603-L628
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L603-L628

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Mathlib.Data.Fintype.Pi
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}
variable (split : Set α → Set ℚ → Set α → Set ℚ × Set ℚ)
variable (X : ℕ → Set α) (Δ : Set α)
variable (hΔ : Δ.Nonempty) (hsplit : SplitSpec split)
include hΔ hsplit

theorem Scott1980.Neighborhood.transfer_double_subset_iff (i j k : ℕ) :
    Δ ∩ X i ∩ X j ⊆ X k ↔ U.master ∩ Yseq split X Δ i ∩ Yseq split X Δ j ⊆ Yseq split X Δ k := by sorry
