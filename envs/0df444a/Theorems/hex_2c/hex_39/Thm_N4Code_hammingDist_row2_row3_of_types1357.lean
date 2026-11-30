-- Prove2me | Theorems.hex_2c.hex_39.Thm_N4Code_hammingDist_row2_row3_of_types1357
-- name    : N4Code.hammingDist_row2_row3_of_types1357
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:15:56.298047+00:00
-- url     : https://prove2.me/theorems/2c3938c2-6c46-597f-b908-802019539157
-- title:
--   N4 Code: hamming Dist row2 row3 of types1357
-- statement:
--   w(c₃⊕c₄) = |1|+|5| for a code with only types 1,3,5,7.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4675-L4695
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4675-L4695

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.hammingDist_row2_row3_of_types1357 {n : ℕ} (C : Code n)
    (h : ∀ t : Fin n, colVal (C t) = 1 ∨ colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 7) :
    hammingDist (row2 C) (row3 C) = count C 1 + count C 5 := by sorry
