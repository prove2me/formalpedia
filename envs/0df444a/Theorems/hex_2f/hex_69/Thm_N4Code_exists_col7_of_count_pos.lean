-- Prove2me | Theorems.hex_2f.hex_69.Thm_N4Code_exists_col7_of_count_pos
-- name    : N4Code.exists_col7_of_count_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:46.446252+00:00
-- url     : https://prove2.me/theorems/2f69a632-9560-4f33-967b-6845f1d0e4c9
-- title:
--   N4 Code: exists col7 of count pos
-- statement:
--   A positive |7| count gives a type-7 column.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L604-L607
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L604-L607

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.exists_col7_of_count_pos {n : ℕ} (C : Code n) (h : 1 ≤ count C 7) :
    ∃ t : Fin n, C t = col7 := by sorry
