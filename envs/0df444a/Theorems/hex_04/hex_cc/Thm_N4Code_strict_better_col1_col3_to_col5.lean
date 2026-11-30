-- Prove2me | Theorems.hex_04.hex_cc.Thm_N4Code_strict_better_col1_col3_to_col5
-- name    : N4Code.strict_better_col1_col3_to_col5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:07.310399+00:00
-- url     : https://prove2.me/theorems/04cc7963-bd1d-5a94-a491-c935eae57618
-- title:
--   N4 Code: strict better col1 col3 to col5
-- statement:
--   The N4 Code construction uses the strict better col1 col3 to col5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L1608-L1660
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L1608-L1660

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.strict_better_col1_col3_to_col5 {n : ℕ} (hn2 : 2 ≤ n) (C : Code n) (t : Fin n)
    (ht : C t = col1) (hall : ∀ u : Fin n, u ≠ t → C u = col3) :
    ∃ D : Code n, UniversalStrictBetter D C := by sorry
