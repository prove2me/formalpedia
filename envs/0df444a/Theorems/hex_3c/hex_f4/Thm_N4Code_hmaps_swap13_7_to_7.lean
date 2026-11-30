-- Prove2me | Theorems.hex_3c.hex_f4.Thm_N4Code_hmaps_swap13_7_to_7
-- name    : N4Code.hmaps_swap13_7_to_7
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:58.159095+00:00
-- url     : https://prove2.me/theorems/3cf4f70b-505f-4666-9802-5d1005f8d7e3
-- title:
--   N4 Code: hmaps swap13 7 to 7
-- statement:
--   The N4 Code construction uses the hmaps swap13 7 to 7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3582-L3585
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3582-L3585

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.hmaps_swap13_7_to_7 (v : ℕ) (hv : v ∈ ({1,2,3,4,5,6,7} : Finset ℕ)) :
    colVal (rowPermute swap13 (colOfNat v)) = 7 ↔ v = 7 := by sorry
