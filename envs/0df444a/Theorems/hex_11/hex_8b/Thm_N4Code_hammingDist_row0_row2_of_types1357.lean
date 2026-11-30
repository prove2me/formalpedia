-- Prove2me | Theorems.hex_11.hex_8b.Thm_N4Code_hammingDist_row0_row2_of_types1357
-- name    : N4Code.hammingDist_row0_row2_of_types1357
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:15:49.125605+00:00
-- url     : https://prove2.me/theorems/118b51eb-7e4c-48af-9ef5-5f5465e91138
-- title:
--   N4 Code: hamming Dist row0 row2 of types1357
-- statement:
--   w(c₁⊕c₃) = |3|+|7| for a code with only types 1,3,5,7.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4627-L4647
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4627-L4647

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.hammingDist_row0_row2_of_types1357 {n : ℕ} (C : Code n)
    (h : ∀ t : Fin n, colVal (C t) = 1 ∨ colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 7) :
    hammingDist (row0 C) (row2 C) = count C 3 + count C 7 := by sorry
