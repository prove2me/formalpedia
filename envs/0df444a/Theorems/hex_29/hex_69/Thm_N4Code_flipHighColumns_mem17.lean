-- Prove2me | Theorems.hex_29.hex_69.Thm_N4Code_flipHighColumns_mem17
-- name    : N4Code.flipHighColumns_mem17
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:14:58.817166+00:00
-- url     : https://prove2.me/theorems/2969c554-5fe4-45a6-9e66-94a227fbc299
-- title:
--   N4 Code: flip High Columns mem17
-- statement:
--   The N4 Code construction uses the flip High Columns mem17 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4044-L4064
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4044-L4064

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.flipHighColumns_mem17 {n : ℕ} (C : Code n)
    (hcols : ∀ t : Fin n, 1 ≤ colVal (C t) ∧ colVal (C t) ≤ 14) (t : Fin n) :
    colVal (flipHighColumns C t) ∈ ({1,2,3,4,5,6,7} : Finset ℕ) := by sorry
