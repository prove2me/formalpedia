-- Prove2me | Theorems.hex_13.hex_03.Thm_N4Code_rowSwap13_col5
-- name    : N4Code.rowSwap13_col5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:20:29.425005+00:00
-- url     : https://prove2.me/theorems/1303de6b-4e5e-4199-890c-dd616756e373
-- title:
--   N4 Code: row Swap13 col5
-- statement:
--   The N4 Code construction uses the row Swap13 col5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L6273-L6277
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L6273-L6277

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.rowSwap13_col5 :
    rowPermute (Equiv.swap ⟨1, by decide⟩ ⟨3, by decide⟩) col5 = col5 := by sorry
