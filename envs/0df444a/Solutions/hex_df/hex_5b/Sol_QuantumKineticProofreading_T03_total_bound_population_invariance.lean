-- Prove2me | solution 1 for QuantumKineticProofreading.T03_total_bound_population_invariance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:36:19.279677+00:00
-- url     : https://prove2.me/submissions/4f109606-53b6-46f2-ab4d-fe634c42a4d2

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading

theorem solution (k a p0 g p1 p2 J : Int)
    (h1 : k * p0 - g * p1 - J = 0) (h2 : a * k * p0 - g * p2 + J = 0) :
    g * (p1 + p2) = (1 + a) * (k * p0) := by
  have hsum : (k * p0 - g * p1 - J) + (a * k * p0 - g * p2 + J) = 0 := by omega
  have hexp : g * (p1 + p2) = g * p1 + g * p2 := Int.mul_add g p1 p2
  have hexp2 : (1 + a) * (k * p0) = k * p0 + a * (k * p0) := by
    rw [Int.add_mul, Int.one_mul]
  have hassoc : a * k * p0 = a * (k * p0) := Int.mul_assoc a k p0
  omega
