-- Prove2me | Theorems.hex_47.hex_f7.Thm_N4Code_n3_classII_113
-- name    : N4Code.n3_classII_113
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:08.903592+00:00
-- url     : https://prove2.me/theorems/47f7dfc6-eb71-566c-99f5-1d5a225eecfe
-- title:
--   N4 Code: n3 class II 113
-- statement:
--   The N4 Code construction uses the n3 class II 113 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1659-L1666
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1659-L1666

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

theorem N4Code.n3_classII_113 (C : Code 3) (h1 : count C 1 = 2) (h3 : count C 3 = 1)
    (h5 : count C 5 = 0) (h6 : count C 6 = 0) : ClassII C := by sorry
