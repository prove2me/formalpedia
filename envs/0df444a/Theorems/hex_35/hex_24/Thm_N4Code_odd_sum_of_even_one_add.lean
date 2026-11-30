-- Prove2me | Theorems.hex_35.hex_24.Thm_N4Code_odd_sum_of_even_one_add
-- name    : N4Code.odd_sum_of_even_one_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:41.581112+00:00
-- url     : https://prove2.me/theorems/3524fd78-93ad-4c55-84ce-8b0b3ddee14d
-- title:
--   N4 Code: odd sum of even one add
-- statement:
--   Even (1 + a + b) forces a + b odd.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3072-L3075
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3072-L3075

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.odd_sum_of_even_one_add {a b : ℕ} (h : Even (1 + a + b)) : Odd (a + b) := by sorry
