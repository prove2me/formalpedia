-- Prove2me | Theorems.hex_1d.hex_e2.Thm_N4Code_remove_type0
-- name    : N4Code.remove_type0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:49.605004+00:00
-- url     : https://prove2.me/theorems/1de25663-19ff-5de3-9042-78b50a131124
-- title:
--   N4 Code: remove type0
-- statement:
--   The N4 Code construction uses the remove type0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3488-L3534
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3488-L3534

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.remove_type0 {n : ℕ} (C : Code n) (h07 : Columns07 C) :
    ∃ C' : Code n, UniversalBetter C' C ∧ Columns07 C' ∧ count C' 0 = 0 := by sorry
