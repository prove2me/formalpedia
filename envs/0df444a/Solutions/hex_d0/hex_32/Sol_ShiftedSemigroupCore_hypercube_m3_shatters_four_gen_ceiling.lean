-- Prove2me | solution 1 for ShiftedSemigroupCore.hypercube_m3_shatters_four_gen_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:05:02.949165+00:00
-- url     : https://prove2.me/submissions/d3fda487-29ca-4102-ae89-be09ac2b284d

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem solution (d : Nat) (hd : 5 ≤ d) :
    2 * (d ^ 2 + d + 1) - 3 < d ^ 3 - (d - 1) ^ 3 := by
  have hdt : d = (d - 5) + 5 := by omega
  generalize ht : d - 5 = t at hdt
  subst hdt
  -- (t+5)^3 - (t+4)^3 = 3t^2 + 27t + 61
  -- 2*((t+5)^2 + (t+5) + 1) - 3 = 2t^2 + 22t + 59
  -- Difference = t^2 + 5t + 2 > 0!
  have h1 : (t + 5) ^ 3 = t * t * t + 15 * (t * t) + 75 * t + 125 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    have ha : (t + 5) * (t + 5) = t * t + 10 * t + 25 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    rw [ha, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have h10 : 10 * t * t = 10 * (t * t) := Nat.mul_assoc 10 t t
    omega
  have h2 : (t + 5 - 1) ^ 3 = t * t * t + 12 * (t * t) + 48 * t + 64 := by
    have h4 : t + 5 - 1 = t + 4 := by omega
    rw [h4]
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    have ha : (t + 4) * (t + 4) = t * t + 8 * t + 16 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    rw [ha, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have h8 : 8 * t * t = 8 * (t * t) := Nat.mul_assoc 8 t t
    omega
  have h3 : (t + 5) ^ 2 = t * t + 10 * t + 25 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  omega
