-- Prove2me | Theorems.hex_12.hex_be.Thm_N4Code_exists_equivalent_columns07
-- name    : N4Code.exists_equivalent_columns07
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:33:43.100036+00:00
-- url     : https://prove2.me/theorems/12be13e4-fda9-5740-8a28-d7bf3f8e0509
-- title:
--   N4 Code: exists equivalent columns07
-- statement:
--   Every code is equivalent to one whose columns all have type in 0..7.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L5679-L5682
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L5679-L5682

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.exists_equivalent_columns07 (n : ℕ) (C : Code n) :
    ∃ C' : Code n, Equivalent C C' ∧ Columns07 C' := by sorry
