-- Prove2me | Theorems.hex_21.hex_64.Thm_N4Code_hammingDist_row2_row3_swapRows01
-- name    : N4Code.hammingDist_row2_row3_swapRows01
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:11:08.057749+00:00
-- url     : https://prove2.me/theorems/21644eb7-b049-4c1a-8095-a0354b99800d
-- title:
--   N4 Code: hamming Dist row2 row3 swap Rows01
-- statement:
--   w(c₃ ⊕ c₄) is preserved by the swap-and-flip equivalence.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1813-L1820
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1813-L1820

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.hammingDist_row2_row3_swapRows01 {n : ℕ} (C : Code n) :
    hammingDist (row2 (swapRows01Code C)) (row3 (swapRows01Code C)) =
      hammingDist (row2 C) (row3 C) := by sorry
