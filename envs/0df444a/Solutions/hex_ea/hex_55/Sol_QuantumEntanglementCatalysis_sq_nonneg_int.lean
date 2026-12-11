-- Prove2me | solution 1 for QuantumEntanglementCatalysis.sq_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:29:08.262932+00:00
-- url     : https://prove2.me/submissions/7735cdef-2a53-4b81-8281-c295464c81d4

theorem solution (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have heq : x * x = (-x) * (-x) := by grind
    rw [heq]
    exact Int.mul_nonneg hneg hneg
