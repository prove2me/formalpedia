-- Prove2me | Theorems.hex_3d.hex_4c.Thm_N4Code_only_types_13456
-- name    : N4Code.only_types_13456
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:12:34.211265+00:00
-- url     : https://prove2.me/theorems/3d4c7396-a567-45ca-8578-6f21be7fc1d1
-- title:
--   N4 Code: only types 13456
-- statement:
--   Corollary `cor:twopo` (Corollary 9): any code with columns 1..6 only has a better code
--   with columns only from types 1,3,5,6.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2741-L2800
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2741-L2800

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.only_types_13456 {n : ℕ} (C : Code n)
    (h : totalCounts C {1, 2, 3, 4, 5, 6} = n) :
    ∃ C' : Code n, UniversalBetter C' C ∧ totalCounts C' {1, 3, 5, 6} = n := by sorry
