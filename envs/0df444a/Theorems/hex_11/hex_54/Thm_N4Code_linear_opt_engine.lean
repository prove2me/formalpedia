-- Prove2me | Theorems.hex_11.hex_54.Thm_N4Code_linear_opt_engine
-- name    : N4Code.linear_opt_engine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:07:52.786822+00:00
-- url     : https://prove2.me/theorems/1154e185-ef60-56ea-b3e8-975b78405d9d
-- title:
--   N4 Code: linear opt engine
-- statement:
--   `thm:linearopt` (Theorem 2) generic descent engine: given two λ-equal ideals `I1`, `I2`
--   and a verifier `rbase` for the terminal triples (spread ≤ 3), both ideals
--   strictly dominate every code with only types 3,5,6 that is not equivalent to
--   either (strong induction on the spread).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L10321-L10397
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L10321-L10397

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.linear_opt_engine {n : ℕ} (I1 I2 : Code n)
    (hEqI : UniversalEqual I1 I2)
    (rbase : ∀ A B C : ℕ, ∀ hsumABC : A + B + C = n, C ≤ B → B ≤ A → A - C ≤ 3 →
        ¬ Equivalent I1 (linCode A B C hsumABC) → ¬ Equivalent I2 (linCode A B C hsumABC) →
          UniversalStrictBetter I1 (linCode A B C hsumABC) ∧
          UniversalStrictBetter I2 (linCode A B C hsumABC)) :
    ∀ a b c : ℕ, ∀ hsum : a + b + c = n,
      ¬ Equivalent I1 (linCode a b c hsum) → ¬ Equivalent I2 (linCode a b c hsum) →
        UniversalStrictBetter I1 (linCode a b c hsum) ∧
        UniversalStrictBetter I2 (linCode a b c hsum) := by sorry
