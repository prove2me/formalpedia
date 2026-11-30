-- Prove2me | Theorems.hex_01.hex_71.Thm_Scott1980_Neighborhood_split_fst_subset
-- name    : Scott1980.Neighborhood.split_fst_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:10:42.409217+00:00
-- url     : https://prove2.me/theorems/01715903-01d9-563c-bfe0-9d99d62f2501
-- title:
--   Neighborhood: split fst subset
-- statement:
--   **A splitting operation's first output is a subset of `B`** (`I ⊆ B`, from `I ∪ J = B`) —
--   a corollary of `SplitSpec` alone, needing no facts about the specific `split`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L219-L222
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L219-L222

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Mathlib.Data.Fintype.Pi
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}

theorem Scott1980.Neighborhood.split_fst_subset {split : Set α → Set ℚ → Set α → Set ℚ × Set ℚ} (hsplit : SplitSpec split)
    {A : Set α} {B : Set ℚ} (hAB : A = ∅ ↔ B = ∅)
    (hBU : B = ∅ ∨ U.mem B) (Xn : Set α) : (split A B Xn).1 ⊆ B := by sorry
