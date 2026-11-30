-- Prove2me | Theorems.hex_18.hex_65.Thm_N4Code_Y3_empty_swapRows01
-- name    : N4Code.Y3_empty_swapRows01
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:11:24.979621+00:00
-- url     : https://prove2.me/theorems/1865a5c8-b84d-45cc-9310-4a5162638ce6
-- title:
--   N4 Code: Y3 empty swap Rows01
-- statement:
--   Y₃-emptiness is invariant under the swap-and-flip equivalence.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1868-L1878
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1868-L1878

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.Y3_empty_swapRows01 {n : ℕ} (C : Code n) (h07 : Columns07 C) (t : Fin n) (hcol : C t = col1) :
    (∀ y : Word n, ¬ Y3 (swapRows01Code C) t y) ↔ (∀ y : Word n, ¬ Y3 C t y) := by sorry
