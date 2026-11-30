-- Prove2me | Theorems.hex_2e.hex_b9.Thm_N4Code_Y3_empty_iff
-- name    : N4Code.Y3_empty_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:01:53.123169+00:00
-- url     : https://prove2.me/theorems/2eb93e7c-7f5b-5072-bf2d-647e65417c42
-- title:
--   N4 Code: Y3 empty iff
-- statement:
--   `thm:even` (Theorem 8) equality part: Y3 = ∅ iff one of the three parity conditions
--   holds (paper §IV-D, Proof of Theorem 8, pp. 154--155).  This is the heavy 16-parity-case analysis of
--   (|2|,|3|,|6|,|7|) with explicit witness constructions; kept as a stub while
--   Phase E is in progress.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1940-L1969
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1940-L1969

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.Y3_empty_iff {n : ℕ} (C : Code n) (t : Fin n) (hcol : C t = col1)
    (heven : Even (hammingDist (row2 C) (row3 C))) (h07 : Columns07 C) :
    (∀ y : Word n, ¬ Y3 C t y) ↔
      (Odd (hammingDist (row0 C) (row2 C)) ∧
        Odd (hammingDist (row1 C) (row2 C))) ∨
      (count C 1 = 1 ∧ count C 2 = 0 ∧ count C 4 = 0 ∧ count C 5 = 0 ∧
          count C 7 = 0 ∧ Odd (count C 3) ∧ Odd (count C 6)) ∨
      (count C 1 = 1 ∧ count C 2 = 0 ∧ count C 4 = 0 ∧ count C 6 = 0 ∧
          count C 7 = 0 ∧ Odd (count C 3) ∧ Odd (count C 5)) := by sorry
