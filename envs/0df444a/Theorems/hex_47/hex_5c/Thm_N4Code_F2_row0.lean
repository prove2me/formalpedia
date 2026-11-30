-- Prove2me | Theorems.hex_47.hex_5c.Thm_N4Code_F2_row0
-- name    : N4Code.F2_row0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:29.729482+00:00
-- url     : https://prove2.me/theorems/475c32bd-7a4c-5cb6-957d-ff7e5132813a
-- title:
--   N4 Code: F2 row0
-- statement:
--   The rows of `F2` are w00..w11 in order.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L80-L80
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L80-L80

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

theorem N4Code.F2_row0 : row F2 0 = w00 := by sorry
