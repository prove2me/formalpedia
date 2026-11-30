-- Prove2me | Theorems.hex_30.hex_fd.Thm_N4Code_lm_caseC_17
-- name    : N4Code.lm_caseC_17
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:16:33.189546+00:00
-- url     : https://prove2.me/theorems/30fd43b8-9d11-46f5-bf13-b502a9db7cc1
-- title:
--   N4 Code: lm case C 17
-- statement:
--   The N4 Code construction uses the lm case C 17 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L5393-L5557
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L5393-L5557

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.lm_caseC_17 (C : Code n)
    (hcols : ∀ t : Fin n, 1 ≤ colVal (C t) ∧ colVal (C t) ≤ 7)
    (h1pos : 0 < count C 1) (h7pos : 0 < count C 7)
    (hnoStrict : ∀ D : Code n, UniversalStrictBetter D C → False) :
    ∃ C' : Code n, Equivalent C C' ∧ (ClassI C' ∨ ClassII C' ∨ ClassIII C') := by sorry
