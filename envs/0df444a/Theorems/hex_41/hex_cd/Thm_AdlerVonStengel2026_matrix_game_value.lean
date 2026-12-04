-- Prove2me | Theorems.hex_41.hex_cd.Thm_AdlerVonStengel2026_matrix_game_value
-- name    : AdlerVonStengel2026.matrix_game_value
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-03T15:38:10.878976+00:00
-- url     : https://prove2.me/theorems/41cd0e8b-1de5-5341-b0da-7e9e8d792732
-- title:
--   Section 2.2: every matrix game has a value (minimax theorem)
-- statement:
--   Every real matrix game $B$ with at least one row and one column has a value: there are $v$, a column strategy $p$ with $Bp\le v\mathbf1$, and a row strategy $q$ with $q^\top B\ge v\mathbf1^\top$.
-- source:
--   I. Adler, B. von Stengel, Simplified Equivalence of Linear Programming and Zero-Sum Games, arXiv:2612.00930v1 (2026), Section 2.2 (von Neumann's minimax theorem, used throughout)

import Definitions.hex_57.hex_ce.Def_AdlerVonStengel2026_Defs
import Mathlib

namespace AdlerVonStengel2026

open Matrix

theorem matrix_game_value {ρ κ : Type*} [Fintype ρ] [Fintype κ] [Nonempty ρ] [Nonempty κ]
    (B : Matrix ρ κ ℝ) : ∃ v, IsValue B v := by sorry

end AdlerVonStengel2026
