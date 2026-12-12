-- Prove2me | solution 2 for ShapiroKaramataAczelVascGeometry.sum1_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:14:29.785815+00:00
-- url     : https://prove2.me/submissions/65ad52f7-549c-4258-ad96-f8046bd003f8

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry

theorem solution (c : Int) (f : Nat → Int) :
    ∀ n : Nat, c * sum1 f n = sum1 (fun i => c * f i) n
  | 0 => by simp [sum1]
  | n + 1 => by rw [sum1, sum1, ← solution c f n]; grind
