-- Prove2me | Theorems.hex_3d.hex_6c.Thm_N4Code_flipBit_comm_flip35
-- name    : N4Code.flipBit_comm_flip35
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:28.905744+00:00
-- url     : https://prove2.me/theorems/3d6c0087-3e55-4a18-a13e-96019576e95b
-- title:
--   N4 Code: flip Bit comm flip35
-- statement:
--   flip35 commutes with flipping the first column.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3767-L3776
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3767-L3776

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.flipBit_comm_flip35 {n3 n5 n6 : ℕ} (t : Fin (n3 + n5 + n6))
    (ht : t.val < n3 + n5) (y : Word (n3 + n5 + n6)) :
    flipBit t (flip35 y) = flip35 (flipBit t y) := by sorry
