-- Prove2me | Theorems.hex_38.hex_68.Thm_N4Code_wordFlip01_self_inverse
-- name    : N4Code.wordFlip01_self_inverse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:11:08.10735+00:00
-- url     : https://prove2.me/theorems/38688cb4-bd57-4034-a637-80e5664aeceb
-- title:
--   N4 Code: word Flip01 self inverse
-- statement:
--   `wordFlip01` is self-inverse.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1751-L1755
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1751-L1755

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.wordFlip01_self_inverse {n : ℕ} (C : Code n) (y : Word n) :
    wordFlip01 C (wordFlip01 C y) = y := by sorry
