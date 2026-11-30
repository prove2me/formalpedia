-- Prove2me | Theorems.hex_17.hex_3c.Thm_Scott1980_Neighborhood_transfer_inter_empty_iffE
-- name    : Scott1980.Neighborhood.transfer_inter_empty_iffE
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:51:33.388328+00:00
-- url     : https://prove2.me/theorems/173c0292-beb4-406b-be45-bb548a5460e4
-- title:
--   Neighborhood: transfer inter empty iff E
-- statement:
--   Intersection transfer, generalized to `E`: `X i ∩ X j` is empty on `Δ` iff `YseqE i ∩ YseqE j`
--   is empty on `E.master`. Mirrors `transfer_inter_empty_iff`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812cYseq.lean#L337-L358
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812cYseq.lean#L337-L358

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

theorem Scott1980.Neighborhood.transfer_inter_empty_iffE (i j : ℕ) :
    Δ ∩ X i ∩ X j = ∅ ↔ E.master ∩ YseqE E split X Δ i ∩ YseqE E split X Δ j = ∅ := by sorry
