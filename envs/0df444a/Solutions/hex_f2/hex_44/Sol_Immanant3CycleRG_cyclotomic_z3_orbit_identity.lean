-- Prove2me | solution 1 for Immanant3CycleRG.cyclotomic_z3_orbit_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:01:10.216438+00:00
-- url     : https://prove2.me/submissions/231ce25b-4343-4ae4-aeb0-1848f79c6220

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem solution (x w : Int) (hw : w * w + w + 1 = 0) :
    (x - 1) * (x - w) * (x - w * w) = x * x * x - 1 := by
  have hw2 : w * w = -w - 1 := by omega
  have hstep1 : (x - 1) * (x - w) = x * x - x - x * w + w := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.one_mul]
    omega
  rw [hstep1, hw2]
  have hneg : x - (-w - 1) = x + w + 1 := by omega
  rw [hneg, Int.mul_add, Int.mul_add, Int.mul_one]
  have ha : (x * x - x - x * w + w) * x = x * x * x - x * x - x * x * w + x * w := by
    rw [Int.add_mul, Int.sub_mul, Int.sub_mul]
    have h1 : x * w * x = x * x * w := by
      rw [Int.mul_assoc, Int.mul_comm w x, ← Int.mul_assoc]
    have h2 : w * x = x * w := Int.mul_comm w x
    rw [h1, h2]
  have hb : (x * x - x - x * w + w) * w = x * x * w - x * w - x * (w * w) + w * w := by
    rw [Int.add_mul, Int.sub_mul, Int.sub_mul, Int.mul_assoc x w w]
  rw [ha, hb, hw2]
  have hxw : x * (-w - 1) = -(x * w) - x := by
    rw [Int.mul_sub, Int.mul_neg, Int.mul_one]
  rw [hxw]
  omega
