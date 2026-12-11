-- Prove2me | solution 1 for WeightedUnionClosed.two_level_exact_range_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:39:15.231842+00:00
-- url     : https://prove2.me/submissions/667dacf8-9588-4da6-8a86-b33e6269820c

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem solution (t1 t2 f1 f2 p q hitMax : Nat)
    (h12 : t1 ≤ t2)
    (hm1 : p * (t1 * f1) ≤ q * hitMax)
    (hm2 : p * (t2 * f2) ≤ q * hitMax) :
    t2 * (p * (t1 * f1 + (t2 - t1) * f2)) ≤ (2 * t2 - t1) * (q * hitMax) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
  have e1 : t1 + d - t1 = d := by omega
  have e2 : 2 * (t1 + d) - t1 = (t1 + d) + d := by omega
  rw [e1, e2]
  generalize q * hitMax = K at *
  have a : (t1 + d) * (p * (t1 * f1)) ≤ (t1 + d) * K := Nat.mul_le_mul_left _ hm1
  have b : d * (p * ((t1 + d) * f2)) ≤ d * K := Nat.mul_le_mul_left _ hm2
  have : (t1 + d) * (p * (t1 * f1 + d * f2)) = (t1 + d) * (p * (t1 * f1)) + d * (p * ((t1 + d) * f2)) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [this, Nat.add_mul (t1 + d) d K]
  omega
