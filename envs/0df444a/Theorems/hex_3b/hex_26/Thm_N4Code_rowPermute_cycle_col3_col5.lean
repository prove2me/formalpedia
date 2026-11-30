-- Prove2me | Theorems.hex_3b.hex_26.Thm_N4Code_rowPermute_cycle_col3_col5
-- name    : N4Code.rowPermute_cycle_col3_col5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:21:32.346931+00:00
-- url     : https://prove2.me/theorems/3b2677a0-1009-52a9-9a3d-d650160d2f17
-- title:
--   N4 Code: row Permute cycle col3 col5
-- statement:
--   The row 3-cycle (1 2 3) maps `col3` to `col5`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8115-L8117
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8115-L8117

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.rowPermute_cycle_col3_col5 :
    rowPermute ((Equiv.swap (1 : Fin 4) (3 : Fin 4)).trans (Equiv.swap (1 : Fin 4) (2 : Fin 4))) col3 = col5 := by sorry
