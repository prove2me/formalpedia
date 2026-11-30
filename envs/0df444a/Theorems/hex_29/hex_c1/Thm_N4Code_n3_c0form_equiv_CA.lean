-- Prove2me | Theorems.hex_29.hex_c1.Thm_N4Code_n3_c0form_equiv_CA
-- name    : N4Code.n3_c0form_equiv_CA
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:53.198595+00:00
-- url     : https://prove2.me/theorems/29c115c0-878c-4281-a53b-2323224cde89
-- title:
--   N4 Code: n3 c0form equiv CA
-- statement:
--   The N4 Code construction uses the n3 c0form equiv CA property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L511-L616
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L511-L616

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

theorem N4Code.n3_c0form_equiv_CA (C0 : Code 3) (h : C0form C0) : Equivalent C0 CA := by sorry
