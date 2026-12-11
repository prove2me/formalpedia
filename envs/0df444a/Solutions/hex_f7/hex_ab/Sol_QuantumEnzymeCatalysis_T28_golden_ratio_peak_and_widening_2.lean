-- Prove2me | solution 2 for QuantumEnzymeCatalysis.T28_golden_ratio_peak_and_widening
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:06:19.952763+00:00
-- url     : https://prove2.me/submissions/f989963f-bf09-47bf-96a7-c869ad56af63

theorem solution :
    ((1236 * 1236 + 2 * 1236 * 1000 - 4 * 1000000 : Int) < 0) ∧
    ((1237 * 1237 + 2 * 1237 * 1000 - 4 * 1000000 : Int) > 0) ∧
    (100000 * 100000 * 5 > 223606 * 223606) ∧ (3606 * 3 > 10000) := by
  decide
