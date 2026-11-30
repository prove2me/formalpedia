-- Prove2me | Theorems.hex_30.hex_f1.Thm_N4Code_count_linCode_5
-- name    : N4Code.count_linCode_5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:07:36.929393+00:00
-- url     : https://prove2.me/theorems/30f1727c-ba7d-5ac8-8cee-341567895aa4
-- title:
--   N4 Code: count lin Code 5
-- statement:
--   `linCode` count of type 5.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8234-L8237
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8234-L8237

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.count_linCode_5 {n a b c : ℕ} (hsum : a + b + c = n) :
    count (linCode a b c hsum) 5 = b := by sorry
