-- Prove2me | Theorems.hex_1c.hex_be.Thm_N4Code_n3_c0form_counts
-- name    : N4Code.n3_c0form_counts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:48.781206+00:00
-- url     : https://prove2.me/theorems/1cbeefd8-cdff-4c7e-ac1c-301f4b4fa556
-- title:
--   N4 Code: n3 c0form counts
-- statement:
--   A C0-form `(3,4)` code has exactly one column of each of the types 0, 5,
--   6 (`thm:0column` (Theorem 6)'s special form).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L296-L307
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L296-L307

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

theorem N4Code.n3_c0form_counts {C0 : Code 3} (h : C0form C0) :
    count C0 0 = 1 ∧ count C0 5 = 1 ∧ count C0 6 = 1 := by sorry
