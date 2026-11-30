-- Prove2me | Theorems.hex_1d.hex_9c.Thm_N4Code_eliminate_type7
-- name    : N4Code.eliminate_type7
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:14:19.959751+00:00
-- url     : https://prove2.me/theorems/1d9ccd3d-a765-4536-ac80-2f2974c57127
-- title:
--   N4 Code: eliminate type7
-- statement:
--   The N4 Code construction uses the eliminate type7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3727-L3794
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3727-L3794

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.eliminate_type7 {n : ℕ} (C : Code n) (h07 : Columns07 C) (h0 : count C 0 = 0) :
    ∃ C' : Code n, UniversalBetter C' C ∧ totalCounts C' {1,2,3,4,5,6} = n := by sorry
