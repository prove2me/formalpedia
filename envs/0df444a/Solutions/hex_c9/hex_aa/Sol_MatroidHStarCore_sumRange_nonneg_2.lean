-- Prove2me | solution 2 for MatroidHStarCore.sumRange_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:35:45.055689+00:00
-- url     : https://prove2.me/submissions/4bd9c338-d2f5-46fe-85f7-87a392a39316

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem solution (n : Nat) (f : Nat → Int) (hf : ∀ i < n, 0 ≤ f i) :
    0 ≤ sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => hf i (by omega))
    have h2 := hf n (by omega)
    omega
