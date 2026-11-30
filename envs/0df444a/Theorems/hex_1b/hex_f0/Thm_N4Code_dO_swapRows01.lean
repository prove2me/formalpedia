-- Prove2me | Theorems.hex_1b.hex_f0.Thm_N4Code_dO_swapRows01
-- name    : N4Code.dO_swapRows01
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:11:10.038452+00:00
-- url     : https://prove2.me/theorems/1bf0b9ba-a014-4ace-a21d-0b38a6289e13
-- title:
--   N4 Code: d O swap Rows01
-- statement:
--   d_O transports through the swap-and-flip equivalence.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1830-L1838
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1830-L1838

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.dO_swapRows01 {n : ℕ} (C : Code n) (h07 : Columns07 C) (y : Word n) :
    dO (swapRows01Code C) (wordFlip01 C y) = dO C y := by sorry
