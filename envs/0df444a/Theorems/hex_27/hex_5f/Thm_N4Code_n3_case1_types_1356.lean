-- Prove2me | Theorems.hex_27.hex_5f.Thm_N4Code_n3_case1_types_1356
-- name    : N4Code.n3_case1_types_1356
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:26.725748+00:00
-- url     : https://prove2.me/theorems/275f6087-576d-5f1e-b1e6-040c0fc0e412
-- title:
--   N4 Code: n3 case1 types 1356
-- statement:
--   With |2|=|4|=|7|=0, the columns of a {1..7}-code have types in {1,3,5,6}.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1971-L1983
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1971-L1983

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

theorem N4Code.n3_case1_types_1356 (C : Code 3)
    (hcols : ∀ t : Fin 3, 1 ≤ colVal (C t) ∧ colVal (C t) ≤ 7)
    (h2 : count C 2 = 0) (h4 : count C 4 = 0) (h7 : count C 7 = 0) (t : Fin 3) :
    colVal (C t) = 1 ∨ colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 6 := by sorry
