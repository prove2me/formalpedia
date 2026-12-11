-- Prove2me | solution 1 for BohrBochnerOpticalBloch.thm04_trace_zero_pigeonhole_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:37:55.780203+00:00
-- url     : https://prove2.me/submissions/5f9aa56e-73e1-4d8a-b11c-f28036fe52e2

theorem solution (k lmax lmin sumRest : Int)
    (hTrace : lmax + sumRest = 0)
    (hLower : (k - 1) * lmin <= sumRest) :
    lmax <= (k - 1) * (-lmin) := by
  have h1 : sumRest = -lmax := by omega
  rw [h1] at hLower
  have h2 : (k - 1) * (-lmin) = -((k - 1) * lmin) := by grind
  omega
