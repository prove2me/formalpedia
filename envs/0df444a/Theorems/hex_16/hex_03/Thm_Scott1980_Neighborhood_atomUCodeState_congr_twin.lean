-- Prove2me | Theorems.hex_16.hex_03.Thm_Scott1980_Neighborhood_atomUCodeState_congr_twin
-- name    : Scott1980.Neighborhood.atomUCodeState_congr_twin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:01:51.124371+00:00
-- url     : https://prove2.me/theorems/16037411-3aa1-5434-8312-5cb6558837d2
-- title:
--   Neighborhood: atom UCode State congr twin
-- statement:
--   **The canonical "positive twin" at depth `n`** shares `k`'s own `(pos, neg, code)` triple, since
--   it agrees with `k` on every bit below `n` (`atomUCodeState_congr` applied to
--   `k % 2ⁿ`/`deltaOf_mod_two_pow_of_lt`/`deltaOf_add_two_pow_of_lt`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L1091-L1098
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L1091-L1098

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.atomUCodeState_congr_twin (n k : ℕ) :
    atomUPos P n (k % 2 ^ n + 2 ^ n) = atomUPos P n k ∧
      atomUNeg P n (k % 2 ^ n + 2 ^ n) = atomUNeg P n k ∧
      atomUCode P n (k % 2 ^ n + 2 ^ n) = atomUCode P n k := by sorry
