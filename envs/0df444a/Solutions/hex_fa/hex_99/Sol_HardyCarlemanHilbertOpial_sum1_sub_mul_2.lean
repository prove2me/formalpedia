-- Prove2me | solution 2 for HardyCarlemanHilbertOpial.sum1_sub_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T12:00:01.889025+00:00
-- url     : https://prove2.me/submissions/f45063cc-b1c1-4ebc-aa83-4d23a1b5c69b

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution (u v w : Nat → Int) :
    ∀ N : Nat,
      sum1 (fun k => (u k - v k) * w k) N
        = sum1 (fun k => u k * w k) N - sum1 (fun k => v k * w k) N := by
  intro N
  induction N with
  | zero => simp [sum1]
  | succ n ih =>
    simp only [sum1, ih]
    grind
