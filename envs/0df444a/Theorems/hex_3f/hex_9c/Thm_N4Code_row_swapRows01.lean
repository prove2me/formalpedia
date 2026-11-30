-- Prove2me | Theorems.hex_3f.hex_9c.Thm_N4Code_row_swapRows01
-- name    : N4Code.row_swapRows01
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:01:51.172397+00:00
-- url     : https://prove2.me/theorems/3f9c74a6-48dc-58b5-b527-70a69179df91
-- title:
--   N4 Code: row swap Rows01
-- statement:
--   Rows of the swapped code are the transformed swapped rows of C.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1788-L1792
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1788-L1792

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.row_swapRows01 {n : ℕ} (C : Code n) (j : Fin 4) :
    row (swapRows01Code C) j = wordTransform (Equiv.refl (Fin n)) (swapFlip01 C) (row C (swap01 j)) := by sorry
