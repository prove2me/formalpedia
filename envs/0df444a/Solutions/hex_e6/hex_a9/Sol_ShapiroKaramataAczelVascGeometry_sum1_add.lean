-- Prove2me | solution 1 for ShapiroKaramataAczelVascGeometry.sum1_add
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:12:58.523462+00:00
-- url     : https://prove2.me/submissions/824f0daf-72e7-406b-9e55-07d1c3d69f92

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry
theorem solution (f g : Nat → Int) :
    ∀ n : Nat, sum1 (fun i => f i + g i) n = sum1 f n + sum1 g n := by
  intro n
  induction n with
  | zero => simp [sum1]
  | succ n ih => simp only [sum1, ih]; omega
