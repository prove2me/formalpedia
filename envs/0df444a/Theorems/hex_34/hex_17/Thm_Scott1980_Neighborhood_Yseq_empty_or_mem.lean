-- Prove2me | Theorems.hex_34.hex_17.Thm_Scott1980_Neighborhood_Yseq_empty_or_mem
-- name    : Scott1980.Neighborhood.Yseq_empty_or_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:36:17.25031+00:00
-- url     : https://prove2.me/theorems/3417c8e9-639f-566b-89ca-59f1c8c0d580
-- title:
--   Neighborhood: Yseq empty or mem
-- statement:
--   `Yseq split X Δ n` is always either empty or a genuine `U`-neighbourhood: it is a finite union
--   (`Fin n → Bool`) of `atomU` pieces, each of which is `∅` or `U.mem` by `atomU_invariant`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L695-L699
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L695-L699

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

theorem Scott1980.Neighborhood.Yseq_empty_or_mem (n : ℕ) : Yseq split X Δ n = ∅ ∨ U.mem (Yseq split X Δ n) := by sorry
