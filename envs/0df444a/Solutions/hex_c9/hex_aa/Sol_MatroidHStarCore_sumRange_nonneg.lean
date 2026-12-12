-- Prove2me | solution 1 for MatroidHStarCore.sumRange_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:31:59.534922+00:00
-- url     : https://prove2.me/submissions/e611dc15-55a9-407b-8ae1-077352b70bc8

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem solution (n : Nat) (f : Nat → Int) (hf : ∀ i < n, 0 ≤ f i) :
    0 ≤ sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange]
    have := ih (fun i hi => hf i (by omega))
    have := hf k (by omega)
    omega
