-- Prove2me | Theorems.hex_1a.hex_5b.Thm_N4Code_totalCounts_rowPermutedCode_into
-- name    : N4Code.totalCounts_rowPermutedCode_into
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:07.090618+00:00
-- url     : https://prove2.me/theorems/1a5bd3b4-c22c-43dc-a2a3-43097f92f9ad
-- title:
--   N4 Code: total Counts row Permuted Code into
-- statement:
--   `totalCounts` transported into a target type set via a row permutation.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2613-L2628
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2613-L2628

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.totalCounts_rowPermutedCode_into {n : ℕ} (ρ : Equiv (Fin 4) (Fin 4)) (C : Code n) (A B : Finset ℕ)
    (hA : totalCounts C A = n)
    (hcol : ∀ t : Fin n, colVal (C t) ∈ A)
    (hmaps : ∀ v ∈ A, colVal (rowPermute ρ (colOfNat v)) ∈ B) :
    totalCounts (rowPermutedCode ρ C) B = n := by sorry
