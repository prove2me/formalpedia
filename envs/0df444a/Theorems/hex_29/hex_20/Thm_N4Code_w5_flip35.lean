-- Prove2me | Theorems.hex_29.hex_20.Thm_N4Code_w5_flip35
-- name    : N4Code.w5_flip35
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:00:42.794801+00:00
-- url     : https://prove2.me/theorems/2920f2dc-8f9e-435e-9d8c-491abce0ad7d
-- title:
--   N4 Code: w5 flip35
-- statement:
--   Flipping the 3/5 bits complements the type-5 weight.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3608-L3669
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3608-L3669

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.w5_flip35 {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6)) :
    w_i (linearCode n3 n5 n6) 5 (flip35 y) = n5 - w_i (linearCode n3 n5 n6) 5 y := by sorry
