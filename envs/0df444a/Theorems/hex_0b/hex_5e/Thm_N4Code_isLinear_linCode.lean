-- Prove2me | Theorems.hex_0b.hex_5e.Thm_N4Code_isLinear_linCode
-- name    : N4Code.isLinear_linCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:07:26.608164+00:00
-- url     : https://prove2.me/theorems/0b5e47e4-645c-5741-bb37-e40c4ea30043
-- title:
--   N4 Code: is Linear lin Code
-- statement:
--   `linCode` (the cast form) is linear when the first two counts are
--   positive.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8222-L8225
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8222-L8225

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.isLinear_linCode {n a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hsum : a + b + c = n) :
    IsLinear (linCode a b c hsum) := by sorry
