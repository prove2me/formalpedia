-- Prove2me | Theorems.hex_2f.hex_54.Thm_N4Code_linY2_Y3_disjoint
-- name    : N4Code.linY2_Y3_disjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:29.342176+00:00
-- url     : https://prove2.me/theorems/2f547ba6-f1df-425d-aaa7-708403a067a8
-- title:
--   N4 Code: lin Y2 Y3 disjoint
-- statement:
--   The N4 Code construction uses the lin Y2 Y3 disjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L917-L919
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L917-L919

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linY2_Y3_disjoint {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) :
    ¬ (linY2 C t y ∧ linY3 C t y) := by sorry
