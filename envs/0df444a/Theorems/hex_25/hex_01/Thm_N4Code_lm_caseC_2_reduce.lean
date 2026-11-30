-- Prove2me | Theorems.hex_25.hex_01.Thm_N4Code_lm_caseC_2_reduce
-- name    : N4Code.lm_caseC_2_reduce
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:16:14.656428+00:00
-- url     : https://prove2.me/theorems/250123b1-314d-467c-9c86-8df1c66c99f0
-- title:
--   N4 Code: lm case C 2 reduce
-- statement:
--   The N4 Code construction uses the lm case C 2 reduce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4976-L5002
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4976-L5002

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.lm_caseC_2_reduce (C : Code n)
    (hcols : ∀ t : Fin n, 1 ≤ colVal (C t) ∧ colVal (C t) ≤ 7)
    (h2 : 0 < count C 2) (h7 : 0 < count C 7) :
    ∃ Ct : Code n, Equivalent C Ct ∧ 0 < count Ct 1 ∧ 0 < count Ct 7 ∧
      (∀ t : Fin n, 1 ≤ colVal (Ct t) ∧ colVal (Ct t) ≤ 7) := by sorry
