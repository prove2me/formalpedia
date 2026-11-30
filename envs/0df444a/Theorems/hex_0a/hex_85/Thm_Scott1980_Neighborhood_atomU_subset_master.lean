-- Prove2me | Theorems.hex_0a.hex_85.Thm_Scott1980_Neighborhood_atomU_subset_master
-- name    : Scott1980.Neighborhood.atomU_subset_master
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:50.977993+00:00
-- url     : https://prove2.me/theorems/0a85d3d3-39c7-56c4-b22d-60723b4b327a
-- title:
--   Neighborhood: atom U subset master
-- statement:
--   The Neighborhood construction uses the atom U subset master property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L440-L443
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L440-L443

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

theorem Scott1980.Neighborhood.atomU_subset_master (δ : ℕ → Bool) (n : ℕ) : atomU split X Δ δ n ⊆ U.master := by sorry
