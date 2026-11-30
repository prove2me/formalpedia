-- Prove2me | Theorems.hex_44.hex_5b.Thm_N4Code_lm_types_1356
-- name    : N4Code.lm_types_1356
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:16:07.903499+00:00
-- url     : https://prove2.me/theorems/445bd9a2-0028-4129-9a19-e789747df0d1
-- title:
--   N4 Code: lm types 1356
-- statement:
--   With |2|=|4|=|7|=0, the columns of a {1..7}-code have types in {1,3,5,6}.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4766-L4778
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4766-L4778

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.lm_types_1356 (C : Code n)
    (hcols : ∀ t : Fin n, 1 ≤ colVal (C t) ∧ colVal (C t) ≤ 7)
    (h2 : count C 2 = 0) (h4 : count C 4 = 0) (h7 : count C 7 = 0) (t : Fin n) :
    colVal (C t) = 1 ∨ colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 6 := by sorry
