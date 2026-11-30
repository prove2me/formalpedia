-- Prove2me | Theorems.hex_2b.hex_ac.Thm_N4Code_col356_val
-- name    : N4Code.col356_val
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:45:20.705266+00:00
-- url     : https://prove2.me/theorems/2bac29df-0da4-566e-bd33-16fc627f4e64
-- title:
--   N4 Code: col356 val
-- statement:
--   `colVal (col356 i) = i` for i ∈ {3,5,6}.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8307-L8311
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8307-L8311

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.col356_val (i : ℕ) (hi : i = 3 ∨ i = 5 ∨ i = 6) : colVal (col356 i) = i := by sorry
