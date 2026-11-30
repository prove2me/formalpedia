-- Prove2me | Theorems.hex_2f.hex_ad.Thm_N4Code_Y5WeightCond_c3zero_w5_unique
-- name    : N4Code.Y5WeightCond_c3zero_w5_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:36:20.715889+00:00
-- url     : https://prove2.me/theorems/2fad1809-74f2-45f5-8fef-95b98d1c2b71
-- title:
--   N4 Code: Y5 Weight Cond c3zero w5 unique
-- statement:
--   The Y5 equation (|3| = 0) determines w5 from (w1, w6).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L4209-L4216
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L4209-L4216

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.Y5WeightCond_c3zero_w5_unique {n : ℕ} (C : Code n) {w1 w5 w5' w6 : ℕ}
    (h1 : Y5WeightCondC3zero C w1 w5 w6) (h2 : Y5WeightCondC3zero C w1 w5' w6) :
    w5 = w5' := by sorry
