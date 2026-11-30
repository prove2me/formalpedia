-- Prove2me | Theorems.hex_1a.hex_6a.Thm_N4Code_Y3_of_dRow2_eq_dRow0_le
-- name    : N4Code.Y3_of_dRow2_eq_dRow0_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:10:03.178059+00:00
-- url     : https://prove2.me/theorems/1a6ae3f6-e812-5b14-8cb9-b9ebf32c6675
-- title:
--   N4 Code: Y3 of d Row2 eq d Row0 le
-- statement:
--   If y t = true and d₂ = d₀ ≤ d₁, d₄ then y ∈ Y₃ (a Y₃¹ witness).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L803-L836
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L803-L836

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.Y3_of_dRow2_eq_dRow0_le {n : ℕ} (C : Code n) (t : Fin n) (y : Word n)
    (hcol : C t = col1) (hyt : y t = true)
    (h20 : dRow C 2 y = dRow C 0 y)
    (h21 : dRow C 2 y ≤ dRow C 1 y)
    (h23 : dRow C 2 y ≤ dRow C 3 y) :
    Y3 C t y := by sorry
