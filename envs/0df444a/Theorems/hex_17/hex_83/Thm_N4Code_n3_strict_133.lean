-- Prove2me | Theorems.hex_17.hex_83.Thm_N4Code_n3_strict_133
-- name    : N4Code.n3_strict_133
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:00:01.787684+00:00
-- url     : https://prove2.me/theorems/1783f13b-2fdd-4120-977a-e3c869a833a3
-- title:
--   N4 Code: n3 strict 133
-- statement:
--   `C(1,2,0)` = (3,5,5) strictly dominates the (1,3,3) variant.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L833-L834
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L833-L834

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

theorem N4Code.n3_strict_133 : UniversalStrictBetter (linearCode 1 2 0) code133 := by sorry
