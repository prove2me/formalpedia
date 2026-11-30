-- Prove2me | Theorems.hex_06.hex_19.Thm_Scott1980_Neighborhood_V_mem_iff_finiteUnion
-- name    : Scott1980.Neighborhood.V_mem_iff_finiteUnion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:44:51.029444+00:00
-- url     : https://prove2.me/theorems/0619f52f-1c77-5e2d-95d1-5aeed78ca7b6
-- title:
--   Neighborhood: V mem iff finite Union
-- statement:
--   **`V.mem` literally matches Scott's "non-empty finite unions of `2^k ℕ + ℓ`, `ℓ < 2^k`"** —
--   reconciles the bookkeeping-free `levelSet` encoding with Exercise 8.12's literal description,
--   mirroring `Definition87.lean`'s `U_mem_iff_scott`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812.lean#L321-L344
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812.lean#L321-L344

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.Combinatorics.Colex
import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem

theorem Scott1980.Neighborhood.V_mem_iff_finiteUnion {X : Set ℕ} :
    V.mem X ↔
      ∃ F : Finset (ℕ × ℕ), (∀ p ∈ F, p.2 < 2 ^ p.1) ∧ X = ⋃ p ∈ F, affine p.1 p.2 ∧ X.Nonempty := by sorry
