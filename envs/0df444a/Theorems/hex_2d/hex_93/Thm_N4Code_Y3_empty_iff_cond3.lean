-- Prove2me | Theorems.hex_2d.hex_93.Thm_N4Code_Y3_empty_iff_cond3
-- name    : N4Code.Y3_empty_iff_cond3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:11:25.655842+00:00
-- url     : https://prove2.me/theorems/2d93b5c1-ec4d-45f6-b56d-7613412b2693
-- title:
--   N4 Code: Y3 empty iff cond3
-- statement:
--   The `thm:even` (Theorem 8) equality characterization restricted to the case
--   w(c₁ ⊕ c₃) odd and w(c₂ ⊕ c₃) even: Y₃ = ∅ iff condition (iii) holds.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1882-L1934
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1882-L1934

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.Y3_empty_iff_cond3 {n : ℕ} (C : Code n) (t : Fin n) (hcol : C t = col1) (h07 : Columns07 C)
    (_hOdd13 : Odd (hammingDist (row0 C) (row2 C)))
    (hEven12 : Even (hammingDist (row1 C) (row2 C)))
    (heven : Even (hammingDist (row2 C) (row3 C))) :
    (∀ y : Word n, ¬ Y3 C t y) ↔
      (count C 1 = 1 ∧ count C 2 = 0 ∧ count C 4 = 0 ∧ count C 6 = 0 ∧
        count C 7 = 0 ∧ Odd (count C 3) ∧ Odd (count C 5)) := by sorry
