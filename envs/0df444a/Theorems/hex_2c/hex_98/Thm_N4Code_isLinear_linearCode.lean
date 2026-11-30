-- Prove2me | Theorems.hex_2c.hex_98.Thm_N4Code_isLinear_linearCode
-- name    : N4Code.isLinear_linearCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:07:26.064213+00:00
-- url     : https://prove2.me/theorems/2c98ee0f-cc4a-51bc-9d9f-619f5e42b462
-- title:
--   N4 Code: is Linear linear Code
-- statement:
--   The canonical code with counts (a,b,c) is linear when a,b > 0.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8209-L8218
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8209-L8218

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.isLinear_linearCode {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) :
    IsLinear (linearCode a b c) := by sorry
