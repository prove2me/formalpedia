-- Prove2me | Theorems.hex_19.hex_7e.Thm_N4Code_n3_classify_class2
-- name    : N4Code.n3_classify_class2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:00:32.956902+00:00
-- url     : https://prove2.me/theorems/197e5616-72fe-44fe-94d1-e1687cbc34ce
-- title:
--   N4 Code: n3 classify class2
-- statement:
--   Strong Class-II n = 3 branch: every Class-II code has a universally strictly better
--   code.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1090-L1093
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1090-L1093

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

theorem N4Code.n3_classify_class2 (C : Code 3) (h : ClassII C) : StrictBetter3 C := by sorry
