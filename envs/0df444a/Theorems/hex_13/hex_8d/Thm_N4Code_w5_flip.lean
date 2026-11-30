-- Prove2me | Theorems.hex_13.hex_8d.Thm_N4Code_w5_flip
-- name    : N4Code.w5_flip
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:49.998785+00:00
-- url     : https://prove2.me/theorems/138db8b7-15ec-4e01-94f7-7d00fab07ad5
-- title:
--   N4 Code: w5 flip
-- statement:
--   Flipping the changed column does not change `w5`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L437-L446
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L437-L446

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.w5_flip {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) (hcol : C t = col3) :
    w_i C 5 (flipBit t y) = w_i C 5 y := by sorry
