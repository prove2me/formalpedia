-- Prove2me | Theorems.hex_0c.hex_01.Thm_N4Code_inSet3_of_equiv
-- name    : N4Code.inSet3_of_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:16:49.739374+00:00
-- url     : https://prove2.me/theorems/0c0148ec-930a-49d0-b403-e6851a5f5693
-- title:
--   N4 Code: in Set3 of equiv
-- statement:
--   Lift `InSet3` along an equivalence.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L625-L628
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L625-L628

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

theorem N4Code.inSet3_of_equiv {C Ct : Code 3} (hEq : Equivalent C Ct) (hIn : InSet3 Ct) :
    InSet3 C := by sorry
