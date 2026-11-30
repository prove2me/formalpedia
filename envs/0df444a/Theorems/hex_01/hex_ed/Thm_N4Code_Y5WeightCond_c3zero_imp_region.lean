-- Prove2me | Theorems.hex_01.hex_ed.Thm_N4Code_Y5WeightCond_c3zero_imp_region
-- name    : N4Code.Y5WeightCond_c3zero_imp_region
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:35:28.166169+00:00
-- url     : https://prove2.me/theorems/01edc2b5-a04d-5c10-b608-dbefa74d1dac
-- title:
--   N4 Code: Y5 Weight Cond c3zero imp region
-- statement:
--   The Y5 conditions (|3| = 0) force the eq:5 region on (w1′, w6) with
--   w1′ = |1| − w1 + 1 (paper eq. 7 → eq. 5; the weaker `≤ |1|+|6|` bound
--   suffices, absorbing the parity slack).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L4181-L4206
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L4181-L4206

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.Y5WeightCond_c3zero_imp_region {n : ℕ} (C : Code n) (w1 w5 w6 : ℕ)
    (hpar36 : Even (count C 3) ↔ Even (count C 6)) (h3 : count C 3 = 0)
    (_hw1pos : 1 ≤ w1) (hw1le : w1 ≤ count C 1) (hw6le : w6 ≤ count C 6)
    (hcond : Y5WeightCondC3zero C w1 w5 w6) :
    count C 6 + 2 ≤ 2 * w6 ∧
      2 * (count C 1 - w1 + 1) + 2 * w6 ≤ count C 1 + count C 6 := by sorry
