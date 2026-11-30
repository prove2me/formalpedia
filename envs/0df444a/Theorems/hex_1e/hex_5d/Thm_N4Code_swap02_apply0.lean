-- Prove2me | Theorems.hex_1e.hex_5d.Thm_N4Code_swap02_apply0
-- name    : N4Code.swap02_apply0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:27:37.881532+00:00
-- url     : https://prove2.me/theorems/1e5d3b9d-bdde-400d-8c75-d945757814d0
-- title:
--   N4 Code: swap02 apply0
-- statement:
--   The N4 Code construction uses the swap02 apply0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2910-L2910
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2910-L2910

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.swap02_apply0 : swap02 0 = (2 : Fin 4) := by sorry
