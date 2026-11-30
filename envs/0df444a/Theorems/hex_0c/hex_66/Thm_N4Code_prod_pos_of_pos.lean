-- Prove2me | Theorems.hex_0c.hex_66.Thm_N4Code_prod_pos_of_pos
-- name    : N4Code.prod_pos_of_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:19:30.803258+00:00
-- url     : https://prove2.me/theorems/0c662cf7-0f32-5187-a515-85bb08a3cc04
-- title:
--   N4 Code: prod pos of pos
-- statement:
--   The N4 Code construction uses the prod pos of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5016-L5022
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5016-L5022

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000

theorem N4Code.prod_pos_of_pos (n : ℕ) (r : ℕ → ℚ) (h : ∀ j, j < n → 0 < r j) :
    0 < ∏ j ∈ Finset.range n, r j := by sorry
