-- Prove2me | Theorems.hex_42.hex_5c.Thm_N4Code_dRow_flip35_03
-- name    : N4Code.dRow_flip35_03
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:39:19.397664+00:00
-- url     : https://prove2.me/theorems/425c6d7e-bf1f-450a-9a70-4078bc818cf0
-- title:
--   N4 Code: d Row flip35 03
-- statement:
--   flip35 swaps rows 0 and 3 of the linear code.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3702-L3711
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3702-L3711

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.dRow_flip35_03 {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6)) :
    dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ (flip35 y) =
      dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y := by sorry
