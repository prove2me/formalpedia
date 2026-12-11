-- Prove2me | solution 2 for WeightedUnionClosed.two_level_exact_range_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:41:06.552836+00:00
-- url     : https://prove2.me/submissions/9dd53d80-6f4e-4acd-9bba-33295a5acec2

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem solution (t1 t2 f1 f2 p q hitMax : Nat)
    (h12 : t1 ≤ t2)
    (hm1 : p * (t1 * f1) ≤ q * hitMax)
    (hm2 : p * (t2 * f2) ≤ q * hitMax) :
    t2 * (p * (t1 * f1 + (t2 - t1) * f2)) ≤ (2 * t2 - t1) * (q * hitMax) := by
  have hsub : t2 + (t2 - t1) = 2 * t2 - t1 := by omega
  have hL : t2 * (p * (t1 * f1 + (t2 - t1) * f2)) =
      t2 * (p * (t1 * f1)) + (t2 - t1) * (p * (t2 * f2)) := by
    have a1 : p * (t1 * f1 + (t2 - t1) * f2) = p * (t1 * f1) + p * ((t2 - t1) * f2) :=
      Nat.mul_add p _ _
    have a2 : t2 * (p * ((t2 - t1) * f2)) = (t2 - t1) * (p * (t2 * f2)) := by
      calc t2 * (p * ((t2 - t1) * f2))
          = p * (t2 * ((t2 - t1) * f2)) := by rw [Nat.mul_left_comm]
        _ = p * ((t2 - t1) * (t2 * f2)) := by rw [Nat.mul_left_comm t2 (t2 - t1) f2]
        _ = (t2 - t1) * (p * (t2 * f2)) := by rw [Nat.mul_left_comm]
    rw [a1, Nat.mul_add, a2]
  have hR : (2 * t2 - t1) * (q * hitMax) =
      t2 * (q * hitMax) + (t2 - t1) * (q * hitMax) := by
    rw [← hsub, Nat.add_mul]
  rw [hL, hR]
  exact Nat.add_le_add (Nat.mul_le_mul_left t2 hm1) (Nat.mul_le_mul_left (t2 - t1) hm2)
