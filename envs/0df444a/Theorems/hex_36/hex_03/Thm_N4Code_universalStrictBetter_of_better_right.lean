-- Prove2me | Theorems.hex_36.hex_03.Thm_N4Code_universalStrictBetter_of_better_right
-- name    : N4Code.universalStrictBetter_of_better_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:56.087874+00:00
-- url     : https://prove2.me/theorems/36035ae5-d043-5a00-a0bd-06c32d5f8d7c
-- title:
--   N4 Code: universal Strict Better of better right
-- statement:
--   Strict then weak universal domination is strict.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7260-L7264
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7260-L7264

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.universalStrictBetter_of_better_right {n : ℕ} {A B C : Code n}
    (hAB : UniversalStrictBetter A B) (hBC : UniversalBetter B C) :
    UniversalStrictBetter A C := by sorry
