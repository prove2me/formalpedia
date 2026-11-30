-- Prove2me | Theorems.hex_43.hex_41.Thm_N4Code_colVal_col3
-- name    : N4Code.colVal_col3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:44.045884+00:00
-- url     : https://prove2.me/theorems/43411d87-b081-4ad6-83b3-84ab8b518baf
-- title:
--   N4 Code: col Val col3
-- statement:
--   `colVal col3 = 3`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L33-L33
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L33-L33

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.colVal_col3 : colVal col3 = 3 := by sorry
