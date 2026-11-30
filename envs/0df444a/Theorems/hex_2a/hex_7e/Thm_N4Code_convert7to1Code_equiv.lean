-- Prove2me | Theorems.hex_2a.hex_7e.Thm_N4Code_convert7to1Code_equiv
-- name    : N4Code.convert7to1Code_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:14:13.493555+00:00
-- url     : https://prove2.me/theorems/2a7e79e1-137b-576f-81a5-dd33d968abe6
-- title:
--   N4 Code: convert7to1 Code equiv
-- statement:
--   The N4 Code construction uses the convert7to1 Code equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3629-L3632
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3629-L3632

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.convert7to1Code_equiv {n : ℕ} (C : Code n) : Equivalent C (convert7to1Code C) := by sorry
