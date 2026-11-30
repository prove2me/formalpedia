-- Prove2me | Theorems.hex_35.hex_bc.Thm_N4Code_swap01_apply2
-- name    : N4Code.swap01_apply2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:59:55.477534+00:00
-- url     : https://prove2.me/theorems/35bcc2b7-8294-45c9-9ac0-26769e0a44c5
-- title:
--   N4 Code: swap01 apply2
-- statement:
--   The N4 Code construction uses the swap01 apply2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1685-L1685
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1685-L1685

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.swap01_apply2 : swap01 2 = (2 : Fin 4) := by sorry
