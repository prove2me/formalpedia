-- Prove2me | solution 1 for SchurMultiplierRicci.isosceles_apex_exact_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:04:13.652808+00:00
-- url     : https://prove2.me/submissions/f0b76e8c-daa3-4367-b9b3-983efe60f801

theorem solution (c k : Int) :
    (1 - c * c) * (k * k) - 2 * (1 - c * c * c) * k + (1 - c * c * c * c) =
    (1 - c) * ((1 + c) * k - (1 + c * c)) * (k - (1 + c)) := by
  grind
