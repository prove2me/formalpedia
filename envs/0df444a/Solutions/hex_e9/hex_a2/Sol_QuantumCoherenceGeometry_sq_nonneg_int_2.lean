-- Prove2me | solution 2 for QuantumCoherenceGeometry.sq_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:23:07.51814+00:00
-- url     : https://prove2.me/submissions/c596eb12-ed13-4142-a7cb-3e55fd53f34b

theorem solution (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hneg : 0 ≤ -x := by omega
    have h : (-x) * (-x) = x * x := by grind
    rw [← h]
    exact Int.mul_nonneg hneg hneg
