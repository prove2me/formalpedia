-- Prove2me | Theorems.hex_42.hex_3a.Thm_Scott1980_Neighborhood_transfer_double_subset_iffE
-- name    : Scott1980.Neighborhood.transfer_double_subset_iffE
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:14:49.421339+00:00
-- url     : https://prove2.me/theorems/423acc26-7149-5ee7-ac0e-9300eefa5240
-- title:
--   Neighborhood: transfer double subset iff E
-- statement:
--   Three-term subset transfer, generalized to `E`: `X i ∩ X j ⊆ X k` (restricted to `Δ`) iff
--   `YseqE i ∩ YseqE j ⊆ YseqE k` (restricted to `E.master`). Mirrors `transfer_double_subset_iff`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812cYseq.lean#L362-L388
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812cYseq.lean#L362-L388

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

theorem Scott1980.Neighborhood.transfer_double_subset_iffE (i j k : ℕ) :
    Δ ∩ X i ∩ X j ⊆ X k ↔
      E.master ∩ YseqE E split X Δ i ∩ YseqE E split X Δ j ⊆ YseqE E split X Δ k := by sorry
