-- Prove2me | Theorems.hex_07.hex_7c.Thm_N4Code_gY1_or_gY4_or_gY5_iff
-- name    : N4Code.gY1_or_gY4_or_gY5_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:16:47.241367+00:00
-- url     : https://prove2.me/theorems/077c0ee4-d013-4aa2-8646-a58cf3fc4601
-- title:
--   N4 Code: g Y1 or g Y4 or g Y5 iff
-- statement:
--   Y1 ∪ Y4 ∪ Y5 = {y : d_O ≤ min(d_P, d_P')} (paper lemma5a).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L495-L527
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L495-L527

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.gY1_or_gY4_or_gY5_iff {n : ℕ} (dO dP : Word n → ℕ) (t : Fin n) (y : Word n)
    (h1 : dO (flipBit t y) ≤ dO y + 1) (h2 : dO y ≤ dO (flipBit t y) + 1)
    (h3 : dP (flipBit t y) ≤ dP y + 1) (h4 : dP y ≤ dP (flipBit t y) + 1) :
    (gY1 dO dP t y ∨ gY4 dO dP t y ∨ gY5 dO dP t y) ↔
      dO y ≤ min (dP y) (dP (flipBit t y)) := by sorry
