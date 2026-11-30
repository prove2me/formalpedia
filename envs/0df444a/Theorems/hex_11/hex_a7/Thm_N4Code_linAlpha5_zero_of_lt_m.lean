-- Prove2me | Theorems.hex_11.hex_a7.Thm_N4Code_linAlpha5_zero_of_lt_m
-- name    : N4Code.linAlpha5_zero_of_lt_m
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:08.27537+00:00
-- url     : https://prove2.me/theorems/11a7e11b-32a1-434f-8dc6-3d0a3f983e32
-- title:
--   N4 Code: lin Alpha5 zero of lt m
-- statement:
--   α⁵(d) = 0 for d < m (eq. cli6: the weight `w5 = d−m` cannot be realized).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4389-L4403
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4389-L4403

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linAlpha5_zero_of_lt_m {n3 n5 n6 d m : ℕ} (hn3 : 0 < n3)
    (hm : n3 + n6 = 2 * m + 1) (hd : d < m) :
    linAlpha5 (linearCode n3 n5 n6) ⟨0, by omega⟩ d = 0 := by sorry
