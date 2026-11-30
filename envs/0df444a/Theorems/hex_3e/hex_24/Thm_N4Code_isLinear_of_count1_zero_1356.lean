-- Prove2me | Theorems.hex_3e.hex_24.Thm_N4Code_isLinear_of_count1_zero_1356
-- name    : N4Code.isLinear_of_count1_zero_1356
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:34.864629+00:00
-- url     : https://prove2.me/theorems/3e2402cd-d0b4-5995-b659-eb7b03c20765
-- title:
--   N4 Code: is Linear of count1 zero 1356
-- statement:
--   A {1,3,5,6}-code with no type-1 columns and at least two positive linear
--   types is linear.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2998-L3014
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2998-L3014

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.isLinear_of_count1_zero_1356 {n : ℕ} (C : Code n)
    (h : totalCounts C {1,3,5,6} = n) (h1 : count C 1 = 0)
    (h2pos : (count C 3 > 0 ∧ count C 5 > 0) ∨ (count C 3 > 0 ∧ count C 6 > 0) ∨
      (count C 5 > 0 ∧ count C 6 > 0)) :
    IsLinear C := by sorry
