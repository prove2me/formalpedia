-- Prove2me | solution 1 for EquiangularLinesCore.odd_q_compression_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:32:23.966562+00:00
-- url     : https://prove2.me/submissions/2c3685ab-0074-4cfd-8933-e6d66dc79206

theorem solution (d e q : Int) :
    (d * (q * q - 1) < (d + e) * (q * q - d)) ↔
      (d * d + (e - 1) * d < e * (q * q)) := by
  have hid : (d + e) * (q * q - d) - d * (q * q - 1) =
      e * (q * q) - (d * d + (e - 1) * d) := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul]
    omega
  omega
