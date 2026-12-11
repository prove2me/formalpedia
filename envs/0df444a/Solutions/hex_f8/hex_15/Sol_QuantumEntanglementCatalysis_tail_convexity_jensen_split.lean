-- Prove2me | solution 1 for QuantumEntanglementCatalysis.tail_convexity_jensen_split
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:29:41.616684+00:00
-- url     : https://prove2.me/submissions/7d214964-1b1e-45d8-a925-7f4e035b1ded

theorem solution (q1 q2 q3 q4 : Int)
    (h12 : q2 ≤ q1) (h23 : q3 ≤ q2) (h34 : q4 ≤ q3) :
    (0 + (q3 + q4)) - 2 * q4 = q3 - q4 ∧
    0 ≤ q3 - q4 ∧
    (q4 + (q2 + q3 + q4)) - 2 * (q3 + q4) = q2 - q3 ∧
    0 ≤ q2 - q3 ∧
    ((q3 + q4) + (q1 + q2 + q3 + q4)) - 2 * (q2 + q3 + q4) = q1 - q2 ∧
    0 ≤ q1 - q2 := by
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
