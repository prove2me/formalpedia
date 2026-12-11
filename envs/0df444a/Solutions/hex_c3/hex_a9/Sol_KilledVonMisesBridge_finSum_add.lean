-- Prove2me | solution 1 for KilledVonMisesBridge.finSum_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:06:26.463677+00:00
-- url     : https://prove2.me/submissions/3eca0b2c-6f9f-4736-94d1-005e852c37c6

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S

open KilledVonMisesBridge

theorem solution (N : Nat) (f g : Nat → Rat) :
    finSum N (fun i => f i + g i) = finSum N f + finSum N g := by
  induction N with
  | zero => simp [finSum]; grind
  | succ k ih =>
    simp only [finSum]
    rw [ih]
    grind
