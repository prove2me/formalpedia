-- Prove2me | Theorems.hex_46.hex_bd.Thm_N4Code_n3_135_equiv_136
-- name    : N4Code.n3_135_equiv_136
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:00:48.944059+00:00
-- url     : https://prove2.me/theorems/46bd0cde-77aa-4ccd-ad30-a817e121277b
-- title:
--   N4 Code: n3 135 equiv 136
-- statement:
--   The N4 Code construction uses the n3 135 equiv 136 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1425-L1472
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1425-L1472

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.n3_135_equiv_136 (C : Code 3)
    (h1 : count C 1 = 1) (h3 : count C 3 = 1) (h5 : count C 5 = 1) (h6 : count C 6 = 0)
    (hcols : ∀ t : Fin 3, colVal (C t) = 1 ∨ colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 6) :
    Equivalent C code136 := by sorry
