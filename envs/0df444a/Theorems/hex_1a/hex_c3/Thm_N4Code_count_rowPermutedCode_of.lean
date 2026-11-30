-- Prove2me | Theorems.hex_1a.hex_c3.Thm_N4Code_count_rowPermutedCode_of
-- name    : N4Code.count_rowPermutedCode_of
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:08.044685+00:00
-- url     : https://prove2.me/theorems/1ac35793-d460-5083-a206-e024c3243396
-- title:
--   N4 Code: count row Permuted Code of
-- statement:
--   Count transport for a row permutation mapping 1..6 types by a known rule.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2506-L2520
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2506-L2520

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.count_rowPermutedCode_of {n : ℕ} (ρ : Equiv (Fin 4) (Fin 4)) (C : Code n) (i j : ℕ)
    (hS : ∀ t : Fin n, colVal (C t) ∈ ({1,2,3,4,5,6} : Finset ℕ))
    (h : ∀ v ∈ ({1,2,3,4,5,6} : Finset ℕ), colVal (rowPermute ρ (colOfNat v)) = i ↔ v = j) :
    count (rowPermutedCode ρ C) i = count C j := by sorry
