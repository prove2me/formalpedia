-- Prove2me | Theorems.hex_42.hex_79.Thm_N4Code_Y5WeightCond_c3zero_inner_le
-- name    : N4Code.Y5WeightCond_c3zero_inner_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:36:23.190599+00:00
-- url     : https://prove2.me/theorems/4279eb4c-6ef8-4b89-8aad-98eecd64af3d
-- title:
--   N4 Code: Y5 Weight Cond c3zero inner le
-- statement:
--   For fixed (w1, w6), the Y5 w5-sum is bounded by the eq:5-region indicator
--   times C(|5|, |5|/2): the equation determines at most one w5, and each binomial
--   is at most the middle one (`Nat.choose_le_middle`).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L4221-L4272
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L4221-L4272

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.Y5WeightCond_c3zero_inner_le {n : ℕ} (C : Code n) (w1 w6 : ℕ)
    (hpar36 : Even (count C 3) ↔ Even (count C 6)) (h3 : count C 3 = 0)
    (hw1pos : 1 ≤ w1) (hw1le : w1 ≤ count C 1) (hw6le : w6 ≤ count C 6) :
    (∑ w5 ∈ Finset.Icc 0 (count C 5),
        if Y5WeightCondC3zero C w1 w5 w6 then Nat.choose (count C 5) w5 else 0) ≤
      if count C 6 + 2 ≤ 2 * w6 ∧ 2 * (count C 1 - w1 + 1) + 2 * w6 ≤ count C 1 + count C 6 then
        Nat.choose (count C 5) (count C 5 / 2)
      else 0 := by sorry
