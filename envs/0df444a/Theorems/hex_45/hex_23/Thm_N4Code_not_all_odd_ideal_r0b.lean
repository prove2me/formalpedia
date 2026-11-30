-- Prove2me | Theorems.hex_45.hex_23.Thm_N4Code_not_all_odd_ideal_r0b
-- name    : N4Code.not_all_odd_ideal_r0b
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:22:37.427214+00:00
-- url     : https://prove2.me/theorems/4523a070-3d8b-4b80-9db6-a75e9313204d
-- title:
--   N4 Code: not all odd ideal r0b
-- statement:
--   The ideal C(k+1,k,k−1) never has all of |3|,|5|,|6| odd.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L9483-L9488
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L9483-L9488

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.not_all_odd_ideal_r0b {k : ℕ} (_hk : 2 ≤ k) :
    ¬ (Odd (k + 1) ∧ Odd k ∧ Odd (k - 1)) := by sorry
