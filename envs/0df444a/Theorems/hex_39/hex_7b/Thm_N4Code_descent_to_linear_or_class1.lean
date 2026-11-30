-- Prove2me | Theorems.hex_39.hex_7b.Thm_N4Code_descent_to_linear_or_class1
-- name    : N4Code.descent_to_linear_or_class1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:40.656339+00:00
-- url     : https://prove2.me/theorems/397b93bc-bd8e-4204-912a-e1fa442d4b8d
-- title:
--   N4 Code: descent to linear or class1
-- statement:
--   Corollary `cor:onepo` (Corollary 10): a non-Class-I code with columns only from types
--   1,3,5,6 and a positive type-1 count has a better linear or Class-I code with
--   strictly smaller |1|.  (`0 < count C 1` is the formalization's stand-in for the
--   paper's "nonlinear", which implies |1| > 0 for a valid (n,4) code; see
--   Notation.md §4.)
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3252-L3280
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3252-L3280

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.descent_to_linear_or_class1 {n : ℕ} (C : Code n)
    (hnc1 : ¬ ClassI C) (h1pos : 0 < count C 1)
    (h : totalCounts C {1, 3, 5, 6} = n) :
    ∃ C' : Code n, (IsLinear C' ∨ ClassI C') ∧ UniversalBetter C' C ∧
      count C' 1 < count C 1 := by sorry
