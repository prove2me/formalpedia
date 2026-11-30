-- Prove2me | Theorems.hex_45.hex_2d.Thm_N4Code_linY3_Y5_disjoint
-- name    : N4Code.linY3_Y5_disjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:17:16.550408+00:00
-- url     : https://prove2.me/theorems/452dc2b2-2b2d-4413-a9ed-3c581a52b9e5
-- title:
--   N4 Code: lin Y3 Y5 disjoint
-- statement:
--   The N4 Code construction uses the lin Y3 Y5 disjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L933-L935
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L933-L935

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linY3_Y5_disjoint {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) :
    ¬ (linY3 C t y ∧ linY5 C t y) := by sorry
