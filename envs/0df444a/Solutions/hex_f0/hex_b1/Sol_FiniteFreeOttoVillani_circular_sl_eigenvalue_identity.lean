-- Prove2me | solution 1 for FiniteFreeOttoVillani.circular_sl_eigenvalue_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:01:34.705668+00:00
-- url     : https://prove2.me/submissions/b67fb012-0f70-4833-b51a-71a62f0b668f

theorem solution (d m : Int) :
    m * (m - 1) - (d - 1) * m = -(m * (d - m)) := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul]
  have hc : d * m = m * d := Int.mul_comm d m
  rw [hc]
  omega
