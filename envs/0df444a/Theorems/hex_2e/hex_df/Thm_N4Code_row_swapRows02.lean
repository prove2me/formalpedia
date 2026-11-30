-- Prove2me | Theorems.hex_2e.hex_df.Thm_N4Code_row_swapRows02
-- name    : N4Code.row_swapRows02
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:24.450798+00:00
-- url     : https://prove2.me/theorems/2edf32f2-3c9b-4b05-8da0-ea1378f850c4
-- title:
--   N4 Code: row swap Rows02
-- statement:
--   Rows of the swapped code are the transformed swapped rows of C.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2963-L2967
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2963-L2967

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.row_swapRows02 {n : ℕ} (C : Code n) (j : Fin 4) :
    row (swapRows02Code C) j = wordTransform (Equiv.refl (Fin n)) (swapFlip02 C) (row C (swap02 j)) := by sorry
