-- Prove2me | Theorems.hex_3b.hex_b3.Thm_N4Code_sum_weights_even
-- name    : N4Code.sum_weights_even
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:11:51.535914+00:00
-- url     : https://prove2.me/theorems/3bb351b5-ad7c-4563-b1f8-b6086fe67e95
-- title:
--   N4 Code: sum weights even
-- statement:
--   The three `thm:even` (Theorem 8) parity weights sum to `2n` for a 1..6-code.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2391-L2396
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2391-L2396

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.sum_weights_even {n : ℕ} (C : Code n) (h : totalCounts C {1,2,3,4,5,6} = n) :
    Even (hammingDist (row1 C) (row2 C) + hammingDist (row2 C) (row3 C) + hammingDist (row1 C) (row3 C)) := by sorry
