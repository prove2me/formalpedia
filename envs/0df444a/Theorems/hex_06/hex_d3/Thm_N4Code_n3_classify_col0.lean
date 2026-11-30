-- Prove2me | Theorems.hex_06.hex_d3.Thm_N4Code_n3_classify_col0
-- name    : N4Code.n3_classify_col0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:56.574836+00:00
-- url     : https://prove2.me/theorems/06d359ba-0295-5afe-9112-38dc8145f2a8
-- title:
--   N4 Code: n3 classify col0
-- statement:
--   Strong n = 3 type-0 branch: either equivalent to one of the five codes, or some code
--   is universally strictly better.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L647-L659
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L647-L659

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

theorem N4Code.n3_classify_col0 (C : Code 3) (t : Fin 3) (ht0 : C t = col0) :
    InSet3 C ∨ StrictBetter3 C := by sorry
