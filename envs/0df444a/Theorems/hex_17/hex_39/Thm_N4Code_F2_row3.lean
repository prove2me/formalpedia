-- Prove2me | Theorems.hex_17.hex_39.Thm_N4Code_F2_row3
-- name    : N4Code.F2_row3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:34.891272+00:00
-- url     : https://prove2.me/theorems/1739a51e-f570-59ce-beba-11d937ea9195
-- title:
--   N4 Code: F2 row3
-- statement:
--   The N4 Code construction uses the F2 row3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L86-L86
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L86-L86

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

theorem N4Code.F2_row3 : row F2 3 = w11 := by sorry
