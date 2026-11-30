-- Prove2me | Theorems.hex_12.hex_88.Thm_N4Code_col1_bit2
-- name    : N4Code.col1_bit2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:07:59.801172+00:00
-- url     : https://prove2.me/theorems/12882a47-dcec-5806-a5dc-78684d79d7fc
-- title:
--   N4 Code: col1 bit2
-- statement:
--   Row 2 of a type-1 column is false; row 3 is true.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L143-L143
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L143-L143

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.col1_bit2 : colBit ⟨2, by decide⟩ col1 = false := by sorry
