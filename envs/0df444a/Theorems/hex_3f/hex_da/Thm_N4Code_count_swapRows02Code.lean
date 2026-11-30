-- Prove2me | Theorems.hex_3f.hex_da.Thm_N4Code_count_swapRows02Code
-- name    : N4Code.count_swapRows02Code
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:04:50.329423+00:00
-- url     : https://prove2.me/theorems/3fda1d4c-a5e8-435a-bc77-e553bec74efb
-- title:
--   N4 Code: count swap Rows02 Code
-- statement:
--   Counts of `swapRows02Code` are the `swapVal02`-relabelled counts of C.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2957-L2960
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2957-L2960

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.count_swapRows02Code {n : ℕ} (C : Code n) (h07 : Columns07 C) (i : ℕ) :
    count (swapRows02Code C) i = count C (swapVal02 i) := by sorry
