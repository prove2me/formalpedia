-- Prove2me | Theorems.hex_06.hex_3d.Thm_N4Code_hammingDist_row0_row3_of_types1356
-- name    : N4Code.hammingDist_row0_row3_of_types1356
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:04:36.445266+00:00
-- url     : https://prove2.me/theorems/063d1671-66d1-4ae9-ae46-a5f19092dce0
-- title:
--   N4 Code: hamming Dist row0 row3 of types1356
-- statement:
--   w(c₁⊕c₄) = |1|+|3|+|5| for a code with only types 1,3,5,6.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2804-L2821
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2804-L2821

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.hammingDist_row0_row3_of_types1356 {n : ℕ} (C : Code n)
    (h : ∀ t : Fin n, colVal (C t) = 1 ∨ colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 6) :
    hammingDist (row0 C) (row3 C) = count C 1 + count C 3 + count C 5 := by sorry
