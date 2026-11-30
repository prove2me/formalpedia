-- Prove2me | Theorems.hex_47.hex_c8.Thm_N4Code_count_ge_two_of_two
-- name    : N4Code.count_ge_two_of_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:09:27.568164+00:00
-- url     : https://prove2.me/theorems/47c886e7-b7a6-4f62-824d-e0be3eef509c
-- title:
--   N4 Code: count ge two of two
-- statement:
--   Two distinct positions of the same type give a count of at least two.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L574-L596
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L574-L596

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.count_ge_two_of_two {n : ℕ} (C : Code n) (i : ℕ) (t1 t2 : Fin n)
    (hne : t1 ≠ t2) (h1 : colVal (C t1) = i) (h2 : colVal (C t2) = i) :
    2 ≤ count C i := by sorry
