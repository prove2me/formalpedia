-- Prove2me | solution 1 for HardyCarlemanHilbertOpial.sum1_sub_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T11:52:21.891353+00:00
-- url     : https://prove2.me/submissions/d9f6d0ba-d9d1-48cd-a033-97bc4f84921b

import Mathlib
import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H
open HardyCarlemanHilbertOpial

theorem solution (u v w : Nat → Int) :
    ∀ N : Nat,
      sum1 (fun k => (u k - v k) * w k) N
        = sum1 (fun k => u k * w k) N - sum1 (fun k => v k * w k) N := by
  intro N; induction N with
  | zero => simp [sum1]
  | succ n ih => simp only [sum1] at *; rw [ih]; ring
