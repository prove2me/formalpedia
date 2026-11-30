-- Prove2me | Theorems.hex_37.hex_90.Thm_N4Code_count_replace_1_3_other
-- name    : N4Code.count_replace_1_3_other
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:43.045799+00:00
-- url     : https://prove2.me/theorems/3790a3a2-70b1-5fe9-a9f6-d3c34f08f210
-- title:
--   N4 Code: count replace 1 3 other
-- statement:
--   Counts of types other than 1 and 3 are unchanged by the 1→3 replacement.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L566-L571
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L566-L571

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.count_replace_1_3_other {n : ℕ} (C : Code n) (t : Fin n) (ht : C t = col1)
    (i : ℕ) (h1 : i ≠ 1) (h3 : i ≠ 3) :
    count (replaceColumn C t col3) i = count C i := by sorry
