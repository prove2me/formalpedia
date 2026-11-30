-- Prove2me | Theorems.hex_45.hex_b5.Thm_N4Code_col0_of_colVal_zero
-- name    : N4Code.col0_of_colVal_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:22:04.409411+00:00
-- url     : https://prove2.me/theorems/45b58b43-3d59-423e-9056-cc99fcf1e797
-- title:
--   N4 Code: col0 of col Val zero
-- statement:
--   A zero-value column is `col0`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8410-L8411
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8410-L8411

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.col0_of_colVal_zero {c : Column} (h : colVal c = 0) : c = col0 := by sorry
