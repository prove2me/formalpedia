-- Prove2me | Theorems.hex_33.hex_a8.Thm_N4Code_linCode_sorted_equiv
-- name    : N4Code.linCode_sorted_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:07:23.689854+00:00
-- url     : https://prove2.me/theorems/33a81763-ff24-58c1-9da7-41d79ebe377a
-- title:
--   N4 Code: lin Code sorted equiv
-- statement:
--   Any triple is equivalent (via row-block swaps) to its sorted version; the
--   spread is unchanged.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7939-L7998
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7939-L7998

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.linCode_sorted_equiv {n : ℕ} {a b c : ℕ} (hsum : a + b + c = n) :
    ∃ A B C : ℕ, ∃ hsumABC : A + B + C = n,
      C ≤ B ∧ B ≤ A ∧
      Equivalent (linCode a b c hsum) (linCode A B C hsumABC) ∧
        max A (max B C) - min A (min B C) = max a (max b c) - min a (min b c) := by sorry
