-- Prove2me | Theorems.hex_1f.hex_1b.Thm_N4Code_card_fin_interval
-- name    : N4Code.card_fin_interval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:16:43.238961+00:00
-- url     : https://prove2.me/theorems/1f1bd58e-093c-4693-afb4-2d2c9b432321
-- title:
--   N4 Code: card fin interval
-- statement:
--   An interval of `Fin n` has the expected cardinality.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L172-L201
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L172-L201

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.card_fin_interval {a m n : ℕ} (h : a + m ≤ n) :
    (Finset.univ.filter (fun t : Fin n => a ≤ t.val ∧ t.val < a + m)).card = m := by sorry
