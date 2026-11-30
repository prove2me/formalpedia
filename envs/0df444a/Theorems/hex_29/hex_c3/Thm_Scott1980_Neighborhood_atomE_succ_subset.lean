-- Prove2me | Theorems.hex_29.hex_c3.Thm_Scott1980_Neighborhood_atomE_succ_subset
-- name    : Scott1980.Neighborhood.atomE_succ_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:24:36.722237+00:00
-- url     : https://prove2.me/theorems/29c3ea07-5f21-57a8-9e77-6dea4df962cc
-- title:
--   Neighborhood: atom E succ subset
-- statement:
--   Corollary of `atomE_invariant`, extracted for reuse: `atomE` only shrinks as `n` grows
--   (mirrors `atomU_succ_subset`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812cYseq.lean#L165-L171
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812cYseq.lean#L165-L171

import Definitions.hex_30.hex_7a.Def_Scott1980_Neighborhood_Exercise812c
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Definitions.hex_fa.hex_43.Def_Scott1980_Neighborhood_Exercise812cYseq
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α γ : Type*}
variable (E : NeighborhoodSystem γ) (split : Set α → Set γ → Set α → Set γ × Set γ)
variable (X : ℕ → Set α) (Δ : Set α)
variable (hΔ : Δ.Nonempty) (hEmne : E.master.Nonempty) (hsplit : SplitSpec' E split)
include hΔ hEmne hsplit

theorem Scott1980.Neighborhood.atomE_succ_subset (δ : ℕ → Bool) (n : ℕ) :
    atomE E split X Δ δ (n + 1) ⊆ atomE E split X Δ δ n := by sorry
