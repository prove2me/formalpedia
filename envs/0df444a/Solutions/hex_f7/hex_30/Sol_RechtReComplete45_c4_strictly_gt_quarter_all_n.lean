-- Prove2me | solution 1 for RechtReComplete45.c4_strictly_gt_quarter_all_n
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T21:03:20.47918+00:00
-- url     : https://prove2.me/submissions/e263f600-6834-459b-ae3e-59d63a973d09

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45
theorem solution (n : Int) (hn : n ≥ 4) : c4Den n < 4 * c4Num n := by
  obtain ⟨y, rfl, hy⟩ : ∃ y : Int, n = 4 + y ∧ 0 ≤ y := ⟨n - 4, by omega, by omega⟩
  have e : 4 * c4Num (4 + y) - c4Den (4 + y) =
      96080 + y * (164112 + y * (111732 + y * (37904 + y * (6408 + y * 432)))) := by
    unfold c4Num c4Den; grind
  have p1 := Int.mul_nonneg hy (by decide : (0:Int) ≤ 432)
  have p2 := Int.mul_nonneg hy (by omega : (0:Int) ≤ 6408 + y * 432)
  have p3 := Int.mul_nonneg hy (by omega : (0:Int) ≤ 37904 + y * (6408 + y * 432))
  have p4 := Int.mul_nonneg hy (by omega : (0:Int) ≤ 111732 + y * (37904 + y * (6408 + y * 432)))
  have p5 := Int.mul_nonneg hy (by omega : (0:Int) ≤ 164112 + y * (111732 + y * (37904 + y * (6408 + y * 432))))
  omega
