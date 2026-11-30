-- Prove2me | Theorems.hex_3c.hex_4f.Thm_N4Code_Y5WeightCond_c3one_low_iff
-- name    : N4Code.Y5WeightCond_c3one_low_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:45:27.184895+00:00
-- url     : https://prove2.me/theorems/3c4f83eb-421a-47fd-b8c0-df3662b498e6
-- title:
--   N4 Code: Y5 Weight Cond c3one low iff
-- statement:
--   The w3 = 0 Y5 conditions equal the low-distance form (eq. of3).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L5423-L5431
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L5423-L5431

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.Y5WeightCond_c3one_low_iff {n : ℕ} (C : Code n) (w1 w5 w6 : ℕ) :
    Y5WeightCondC3one C 0 w1 w5 w6 ↔ Y5LowCondC3one C w1 w5 w6 := by sorry
