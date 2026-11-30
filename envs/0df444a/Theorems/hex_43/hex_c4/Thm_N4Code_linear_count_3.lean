-- Prove2me | Theorems.hex_43.hex_c4.Thm_N4Code_linear_count_3
-- name    : N4Code.linear_count_3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:37.432806+00:00
-- url     : https://prove2.me/theorems/43c463a4-4eab-41d1-b1b7-e2babd7f798e
-- title:
--   N4 Code: linear count 3
-- statement:
--   `|3|` of `C(n3,n5,n6)` is `n3`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L235-L239
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L235-L239

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linear_count_3 {n3 n5 n6 : ℕ} : count (linearCode n3 n5 n6) 3 = n3 := by sorry
