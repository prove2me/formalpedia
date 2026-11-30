-- Prove2me | Theorems.hex_32.hex_1d.Thm_N4Code_linCode_m1_direct_transport
-- name    : N4Code.linCode_m1_direct_transport
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:21:09.642262+00:00
-- url     : https://prove2.me/theorems/321d6241-ff37-4a7c-9f97-e6cbf8b12efa
-- title:
--   N4 Code: lin Code m1 direct transport
-- statement:
--   Transport a direct 3→5 comparison to `linCode` form.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7751-L7781
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7751-L7781

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.linCode_m1_direct_transport {n a b c : ℕ} (_ha : 1 ≤ a) (hsum : a + b + c = n)
    (hsum' : (a - 1) + (b + 1) + c = n)
    (h : UniversalStrictBetter
      (cast (congrArg Code (by omega : (a - 1) + (b + 1) + c = a + b + c))
        (linearCode (a - 1) (b + 1) c))
      (linearCode a b c)) :
    UniversalStrictBetter (linCode (a - 1) (b + 1) c hsum') (linCode a b c hsum) := by sorry
