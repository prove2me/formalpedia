-- Prove2me | Theorems.hex_39.hex_eb.Thm_Scott1980_Neighborhood_eq_of_deltaOf_agree_of_lt_two_pow
-- name    : Scott1980.Neighborhood.eq_of_deltaOf_agree_of_lt_two_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:05:49.193534+00:00
-- url     : https://prove2.me/theorems/39eb9068-a674-5553-9bca-af82434fff17
-- title:
--   Neighborhood: eq of delta Of agree of lt two pow
-- statement:
--   **Uniqueness of a bit-source below `2ⁿ`**: two bit-sources agreeing on every bit below `n` and
--   both `< 2ⁿ` are equal (every bit at or above `n` is forced `false` by the bound, so agreement below
--   `n` becomes agreement everywhere, and `Nat.eq_of_testBit_eq` finishes).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L1040-L1049
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L1040-L1049

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.eq_of_deltaOf_agree_of_lt_two_pow {n i j : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n)
    (hagree : ∀ l < n, deltaOf i l = deltaOf j l) : i = j := by sorry
