-- Prove2me | Theorems.hex_31.hex_b5.Thm_N4Code_counts_not_two_pos_of_not_linear
-- name    : N4Code.counts_not_two_pos_of_not_linear
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:05:15.074807+00:00
-- url     : https://prove2.me/theorems/31b50a54-3856-5328-b19a-024e536936e1
-- title:
--   N4 Code: counts not two pos of not linear
-- statement:
--   The N4 Code construction uses the counts not two pos of not linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3872-L3885
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3872-L3885

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.counts_not_two_pos_of_not_linear {n : ℕ} (C : Code n)
    (htypes : ∀ t : Fin n, colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 6)
    (hnlin : ¬ IsLinear C) :
    ¬ ((count C 3 > 0 ∧ count C 5 > 0) ∨ (count C 3 > 0 ∧ count C 6 > 0) ∨
      (count C 5 > 0 ∧ count C 6 > 0)) := by sorry
