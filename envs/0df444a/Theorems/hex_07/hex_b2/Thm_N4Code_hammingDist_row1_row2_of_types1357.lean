-- Prove2me | Theorems.hex_07.hex_b2.Thm_N4Code_hammingDist_row1_row2_of_types1357
-- name    : N4Code.hammingDist_row1_row2_of_types1357
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:15:48.394851+00:00
-- url     : https://prove2.me/theorems/07b2e5ce-c0f2-453e-858d-69abd469dc7e
-- title:
--   N4 Code: hamming Dist row1 row2 of types1357
-- statement:
--   w(c₂⊕c₃) = |3|+|5| for a code with only types 1,3,5,7.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4651-L4671
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4651-L4671

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.hammingDist_row1_row2_of_types1357 {n : ℕ} (C : Code n)
    (h : ∀ t : Fin n, colVal (C t) = 1 ∨ colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 7) :
    hammingDist (row1 C) (row2 C) = count C 3 + count C 5 := by sorry
