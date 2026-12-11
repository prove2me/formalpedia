-- Prove2me | solution 1 for RechtReComplete45.c4_strictly_lt_one_all_n
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T21:03:23.157865+00:00
-- url     : https://prove2.me/submissions/5bd9a79a-e3bf-4e1c-8398-ea34dc88c644

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45
theorem solution (n : Int) (hn : n ≥ 4) : c4Num n < c4Den n := by
  obtain ⟨y, rfl, hy⟩ : ∃ y : Int, n = 4 + y ∧ 0 ≤ y := ⟨n - 4, by omega, by omega⟩
  have e : c4Den (4 + y) - c4Num (4 + y) =
      2224 + y * (20208 + y * (31116 + y * (20656 + y * (6984 + y * (1188 + y * 81))))) := by
    unfold c4Num c4Den; grind
  have p0 := Int.mul_nonneg hy (by decide : (0:Int) ≤ 81)
  have p1 := Int.mul_nonneg hy (by omega : (0:Int) ≤ 1188 + y * 81)
  have p2 := Int.mul_nonneg hy (by omega : (0:Int) ≤ 6984 + y * (1188 + y * 81))
  have p3 := Int.mul_nonneg hy (by omega : (0:Int) ≤ 20656 + y * (6984 + y * (1188 + y * 81)))
  have p4 := Int.mul_nonneg hy (by omega : (0:Int) ≤ 31116 + y * (20656 + y * (6984 + y * (1188 + y * 81))))
  have p5 := Int.mul_nonneg hy (by omega : (0:Int) ≤ 20208 + y * (31116 + y * (20656 + y * (6984 + y * (1188 + y * 81)))))
  omega
