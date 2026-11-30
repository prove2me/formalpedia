-- Prove2me | Theorems.hex_3a.hex_7a.Thm_N4Code_rowPermute_cycle_col5_col6
-- name    : N4Code.rowPermute_cycle_col5_col6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:21:27.202652+00:00
-- url     : https://prove2.me/theorems/3a7aeebe-b55f-4361-8893-64e136d8111b
-- title:
--   N4 Code: row Permute cycle col5 col6
-- statement:
--   The row 3-cycle (1 2 3) maps `col5` to `col6`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8121-L8123
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8121-L8123

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.rowPermute_cycle_col5_col6 :
    rowPermute ((Equiv.swap (1 : Fin 4) (3 : Fin 4)).trans (Equiv.swap (1 : Fin 4) (2 : Fin 4))) col5 = col6 := by sorry
