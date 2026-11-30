-- Prove2me | Theorems.hex_30.hex_a8.Thm_N4Code_hammingDist_row2_row3_eq
-- name    : N4Code.hammingDist_row2_row3_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:59:48.482881+00:00
-- url     : https://prove2.me/theorems/30a82a86-57bc-5fe8-8496-c5c3554e2f9f
-- title:
--   N4 Code: hamming Dist row2 row3 eq
-- statement:
--   w(c₃ ⊕ c₄) = |1|+|2|+|5|+|6| for a Columns07 code.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L750-L774
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L750-L774

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.hammingDist_row2_row3_eq {n : ℕ} (C : Code n) (h07 : Columns07 C) :
    hammingDist (row2 C) (row3 C) = count C 1 + count C 2 + count C 5 + count C 6 := by sorry
