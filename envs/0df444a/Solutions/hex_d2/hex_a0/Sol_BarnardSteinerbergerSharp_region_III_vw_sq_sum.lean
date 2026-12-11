-- Prove2me | solution 1 for BarnardSteinerbergerSharp.region_III_vw_sq_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:48:29.087898+00:00
-- url     : https://prove2.me/submissions/49b17d88-926b-4728-9cdb-9fb0c5a8a419

theorem solution (c s : Int) :
    (c + s) * (c + s) + (c - s) * (c - s) = 2 * (c * c) + 2 * (s * s) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  have hc : s * c = c * s := Int.mul_comm s c
  omega
