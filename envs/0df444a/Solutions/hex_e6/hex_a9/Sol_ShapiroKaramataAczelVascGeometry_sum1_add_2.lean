-- Prove2me | solution 2 for ShapiroKaramataAczelVascGeometry.sum1_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:14:18.367524+00:00
-- url     : https://prove2.me/submissions/10ea8a85-ce8c-484a-bd4c-2495f6181973

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry

theorem solution (f g : Nat → Int) :
    ∀ n : Nat, sum1 (fun i => f i + g i) n = sum1 f n + sum1 g n
  | 0 => by simp [sum1]
  | n + 1 => by rw [sum1, sum1, sum1, solution f g n]; omega
