-- Prove2me | solution 1 for BrauerEPRMatching.pure_algo_crossing_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T06:00:46.785075+00:00
-- url     : https://prove2.me/submissions/09b9b44e-ea9c-43b8-978b-77472b6e9293

theorem solution (d : Int) :
    d * (d + 1) = d * d + ((d + 1) - 1) := by
  rw [Int.mul_add, Int.mul_one]; omega
