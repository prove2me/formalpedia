-- Prove2me | Theorems.hex_08.hex_d6.Thm_N4Code_spread_decrease_m2
-- name    : N4Code.spread_decrease_m2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:58.336372+00:00
-- url     : https://prove2.me/theorems/08d6bbc6-6c6c-5a1c-9723-22c1d572dd9e
-- title:
--   N4 Code: spread decrease m2
-- statement:
--   The spread of the move `(a,b,c) ↦ (a−2,b,c+2)` decreases (n = 3k−1
--   descent, cases 1-3/1-4).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7362-L7383
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7362-L7383

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.spread_decrease_m2 {a b c : ℕ} (h1 : c ≤ b) (h2 : b ≤ a) (hsp : 3 ≤ a - c) :
    max (a - 2) (max b (c + 2)) - min (a - 2) (min b (c + 2)) < a - c := by sorry
