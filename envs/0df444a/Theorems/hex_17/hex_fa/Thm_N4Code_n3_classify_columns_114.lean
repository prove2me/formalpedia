-- Prove2me | Theorems.hex_17.hex_fa.Thm_N4Code_n3_classify_columns_114
-- name    : N4Code.n3_classify_columns_114
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:36.975468+00:00
-- url     : https://prove2.me/theorems/17fa7227-b654-4989-b11f-61749b9e2f28
-- title:
--   N4 Code: n3 classify columns 114
-- statement:
--   Strong full n = 3 classification: every `(3,4)` code is either equivalent to one of the
--   five codes, or has a universally strictly better code.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L2232-L2249
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L2232-L2249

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

theorem N4Code.n3_classify_columns_114 (C : Code 3) : InSet3 C ∨ StrictBetter3 C := by sorry
