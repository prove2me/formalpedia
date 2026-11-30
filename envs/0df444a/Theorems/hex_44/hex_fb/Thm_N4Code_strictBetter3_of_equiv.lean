-- Prove2me | Theorems.hex_44.hex_fb.Thm_N4Code_strictBetter3_of_equiv
-- name    : N4Code.strictBetter3_of_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:17:20.700241+00:00
-- url     : https://prove2.me/theorems/44fb5a5d-503e-484a-b9c8-a3cac6350ce1
-- title:
--   N4 Code: strict Better3 of equiv
-- statement:
--   Lift `StrictBetter3` along an equivalence.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L631-L635
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L631-L635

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

theorem N4Code.strictBetter3_of_equiv {C Ct : Code 3} (hEq : Equivalent C Ct) (hS : StrictBetter3 Ct) :
    StrictBetter3 C := by sorry
