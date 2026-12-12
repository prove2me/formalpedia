-- Prove2me | solution 1 for ShapiroKaramataAczelVascGeometry.sum1_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:13:00.697758+00:00
-- url     : https://prove2.me/submissions/6aff3c1d-8468-4fd3-bc86-c8ac09553856

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry
theorem solution (c : Int) (f : Nat → Int) :
    ∀ n : Nat, c * sum1 f n = sum1 (fun i => c * f i) n := by
  intro n
  induction n with
  | zero => simp [sum1]
  | succ n ih => simp only [sum1, Int.mul_add, ih]
