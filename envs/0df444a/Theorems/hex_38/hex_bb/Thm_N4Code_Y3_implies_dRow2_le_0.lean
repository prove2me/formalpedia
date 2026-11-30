-- Prove2me | Theorems.hex_38.hex_bb.Thm_N4Code_Y3_implies_dRow2_le_0
-- name    : N4Code.Y3_implies_dRow2_le_0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:10:01.932731+00:00
-- url     : https://prove2.me/theorems/38bbfaf3-b2ae-54b9-bd5c-efcd35ec9ec6
-- title:
--   N4 Code: Y3 implies d Row2 le 0
-- statement:
--   y ∈ Y₃ forces d₂ ≤ d₁ (because d_P = d_O).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L793-L800
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L793-L800

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.Y3_implies_dRow2_le_0 {n : ℕ} (C : Code n) (t : Fin n) (y : Word n)
    (hy : Y3 C t y) : dRow C 2 y ≤ dRow C 0 y := by sorry
