-- Prove2me | Theorems.hex_23.hex_fd.Thm_N4Code_dRow3_flip_col1
-- name    : N4Code.dRow3_flip_col1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:22:50.517799+00:00
-- url     : https://prove2.me/theorems/23fd0551-9644-595a-9226-cd7b1538c0eb
-- title:
--   N4 Code: d Row3 flip col1
-- statement:
--   Flipping bit t changes the row-3 distance by ∓1 (changed column is type 1).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L155-L159
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L155-L159

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.dRow3_flip_col1 {n : ℕ} (C : Code n) (t : Fin n) (y : Word n)
    (hcol : C t = col1) :
    (y t = true → dRow C 3 (flipBit t y) = dRow C 3 y + 1) ∧
      (y t = false → dRow C 3 (flipBit t y) = dRow C 3 y - 1) := by sorry
