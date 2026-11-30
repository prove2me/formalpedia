-- Prove2me | Theorems.hex_3b.hex_e7.Thm_N4Code_F2_rows_all
-- name    : N4Code.F2_rows_all
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:24:55.640362+00:00
-- url     : https://prove2.me/theorems/3be7eb89-9d53-5dac-a6ec-95b664b539f2
-- title:
--   N4 Code: F2 rows all
-- statement:
--   The rows of `F2` are exactly the four words.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L89-L94
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L89-L94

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

theorem N4Code.F2_rows_all (y : Word 2) : ∃ j : Fin 4, row F2 j = y := by sorry
