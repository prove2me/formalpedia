-- Prove2me | solution 1 for QuantumImmunology.T11_second_liouville_integral_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:26:16.013137+00:00
-- url     : https://prove2.me/submissions/72e3f9c3-7ed2-4bd6-b2e9-ebcb42f23d5b

theorem solution (alpha beta dot : Int) :
    (beta - alpha) * dot - (-(alpha * dot)) - (beta * dot) = 0 := by
  rw [Int.sub_mul]
  omega
