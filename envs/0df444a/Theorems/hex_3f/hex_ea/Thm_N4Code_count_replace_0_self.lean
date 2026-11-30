-- Prove2me | Theorems.hex_3f.hex_ea.Thm_N4Code_count_replace_0_self
-- name    : N4Code.count_replace_0_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:07:37.602617+00:00
-- url     : https://prove2.me/theorems/3fea690f-9b81-46dd-8031-187fe60ba3b9
-- title:
--   N4 Code: count replace 0 self
-- statement:
--   The N4 Code construction uses the count replace 0 self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8257-L8261
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8257-L8261

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.count_replace_0_self {n : ℕ} (C : Code n) (t : Fin n) (s' : Column) (h0 : C t = col0)
    (hs : colVal s' ≠ 0) : count (replaceColumn C t s') (colVal s') = count C (colVal s') + 1 := by sorry
