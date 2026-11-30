-- Prove2me | Theorems.hex_2e.hex_c1.Thm_N4Code_n3_strict_155
-- name    : N4Code.n3_strict_155
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:00:10.058605+00:00
-- url     : https://prove2.me/theorems/2ec12484-99b9-4353-af34-2a7e719e5129
-- title:
--   N4 Code: n3 strict 155
-- statement:
--   `C(1,2,0)` strictly dominates the (1,5,5) variant.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L838-L839
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L838-L839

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

theorem N4Code.n3_strict_155 : UniversalStrictBetter (linearCode 1 2 0) code155 := by sorry
