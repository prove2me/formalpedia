-- Prove2me | solution 2 for OV82.sumRange_even_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:44:55.000316+00:00
-- url     : https://prove2.me/submissions/29a08d7c-abec-4c90-aafc-5ef2d2504cf1

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem solution (f : Nat → Int) (m : Nat)
    (h : ∀ k, k ≤ m → f k % 2 = 0) : sumRange f m % 2 = 0 := by
  induction m with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ m ih =>
    simp only [sumRange]
    have h1 := ih (fun k hk => h k (by omega))
    have h2 := h (m + 1) (Nat.le_refl _)
    omega
