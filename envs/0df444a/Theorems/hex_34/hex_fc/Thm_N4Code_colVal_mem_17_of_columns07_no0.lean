-- Prove2me | Theorems.hex_34.hex_fc.Thm_N4Code_colVal_mem_17_of_columns07_no0
-- name    : N4Code.colVal_mem_17_of_columns07_no0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:05:04.045632+00:00
-- url     : https://prove2.me/theorems/34fca696-a95f-55b2-aa56-c6c7c8b62e4e
-- title:
--   N4 Code: col Val mem 17 of columns07 no0
-- statement:
--   The N4 Code construction uses the col Val mem 17 of columns07 no0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3605-L3614
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3605-L3614

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.colVal_mem_17_of_columns07_no0 {n : ℕ} (C : Code n) (h07 : Columns07 C)
    (h0 : count C 0 = 0) (t : Fin n) : colVal (C t) ∈ ({1,2,3,4,5,6,7} : Finset ℕ) := by sorry
