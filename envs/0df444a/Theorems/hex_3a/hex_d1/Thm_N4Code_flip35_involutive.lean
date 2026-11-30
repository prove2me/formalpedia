-- Prove2me | Theorems.hex_3a.hex_d1.Thm_N4Code_flip35_involutive
-- name    : N4Code.flip35_involutive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:27.799249+00:00
-- url     : https://prove2.me/theorems/3ad1fd4a-7b33-4628-9e35-7171e3ac442c
-- title:
--   N4 Code: flip35 involutive
-- statement:
--   The N4 Code construction uses the flip35 involutive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3538-L3541
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3538-L3541

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.flip35_involutive {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6)) :
    flip35 (flip35 y) = y := by sorry
