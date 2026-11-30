-- Prove2me | Theorems.hex_05.hex_7c.Thm_N4Code_colVal_swapRows02_of_le7
-- name    : N4Code.colVal_swapRows02_of_le7
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:21.814893+00:00
-- url     : https://prove2.me/theorems/057c1f46-7170-48f8-8b1c-37f678dbbf88
-- title:
--   N4 Code: col Val swap Rows02 of le7
-- statement:
--   The N4 Code construction uses the col Val swap Rows02 of le7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2919-L2923
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2919-L2923

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.colVal_swapRows02_of_le7 (v : ℕ) (hv : v ≤ 7) :
    colVal (rowPermute swap02
      (if 7 < colVal (rowPermute swap02 (colOfNat v)) then flipCol (colOfNat v)
        else colOfNat v)) = swapVal02 v := by sorry
