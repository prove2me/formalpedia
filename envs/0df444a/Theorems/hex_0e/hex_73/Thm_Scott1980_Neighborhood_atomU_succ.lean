-- Prove2me | Theorems.hex_0e.hex_73.Thm_Scott1980_Neighborhood_atomU_succ
-- name    : Scott1980.Neighborhood.atomU_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:10:42.686104+00:00
-- url     : https://prove2.me/theorems/0e735c1a-1f66-524f-830f-5473bedf4f65
-- title:
--   Neighborhood: atom U succ
-- statement:
--   The Neighborhood construction uses the atom U succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L253-L256
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L253-L256

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Mathlib.Data.Fintype.Pi
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}
variable (split : Set α → Set ℚ → Set α → Set ℚ × Set ℚ)
variable (X : ℕ → Set α) (Δ : Set α)

theorem Scott1980.Neighborhood.atomU_succ (δ : ℕ → Bool) (n : ℕ) :
    atomU split X Δ δ (n + 1) =
      if δ n then (split (genAtom X Δ δ n) (atomU split X Δ δ n) (X n)).1
      else (split (genAtom X Δ δ n) (atomU split X Δ δ n) (X n)).2 := by sorry
