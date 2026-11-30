-- Prove2me | Theorems.hex_1b.hex_6f.Thm_N4Code_count5_sub_w5Arg_of_eq
-- name    : N4Code.count5_sub_w5Arg_of_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:47:39.963715+00:00
-- url     : https://prove2.me/theorems/1b6f4719-4e1d-56ef-ad95-7f641255043a
-- title:
--   N4 Code: count5 sub w5 Arg of eq
-- statement:
--   Substituting `w5 = w5Arg C w6` into `count C 5 - w5` gives the weight-free
--   half-sum expression `(count C 5 + count C 6)/2 - w6` (paper `eq:5yc2` with
--   |1| = 1).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1291-L1324
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1291-L1324

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.count5_sub_w5Arg_of_eq {n : ℕ} (C : Code n) (w6 : ℕ)
    (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (heq : count C 6 + 2 * w5Arg C w6 = count C 5 + 2 * w6) :
    count C 5 - w5Arg C w6 = (count C 5 + count C 6) / 2 - w6 := by sorry
