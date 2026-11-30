-- Prove2me | Theorems.hex_16.hex_d2.Thm_N4Code_colVal_swapRows02Code
-- name    : N4Code.colVal_swapRows02Code
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:04:48.516256+00:00
-- url     : https://prove2.me/theorems/16d27765-266b-5c42-8266-45e4de2b22f9
-- title:
--   N4 Code: col Val swap Rows02 Code
-- statement:
--   The type number of a column of `swapRows02Code` is `swapVal02` of the
--   original type number (for a Columns07 code).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2927-L2932
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2927-L2932

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.colVal_swapRows02Code {n : ℕ} (C : Code n) (h07 : Columns07 C) (u : Fin n) :
    colVal (swapRows02Code C u) = swapVal02 (colVal (C u)) := by sorry
