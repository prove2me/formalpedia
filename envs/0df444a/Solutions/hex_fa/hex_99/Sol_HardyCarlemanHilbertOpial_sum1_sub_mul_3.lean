-- Prove2me | solution 3 for HardyCarlemanHilbertOpial.sum1_sub_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:38:02.026776+00:00
-- url     : https://prove2.me/submissions/785f1c1b-30a9-4fcc-a0f2-837440318eba

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution (u v w : Nat → Int) :
    ∀ N : Nat,
      sum1 (fun k => (u k - v k) * w k) N
        = sum1 (fun k => u k * w k) N - sum1 (fun k => v k * w k) N
  | 0 => by simp [sum1]
  | m + 1 => by
    have ih := solution u v w m
    simp only [sum1]; grind
