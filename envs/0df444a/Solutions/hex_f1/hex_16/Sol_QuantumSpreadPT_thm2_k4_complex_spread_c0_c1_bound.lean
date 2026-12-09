-- Prove2me | solution 1 for QuantumSpreadPT.thm2_k4_complex_spread_c0_c1_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:03:02.847606+00:00
-- url     : https://prove2.me/submissions/e62ccac4-1164-4f43-afa2-27b67c40230a

import Definitions.hex_bd.hex_ac.Def_QuantumSpreadPhaseTransitionCore_9RJV71

open QuantumSpreadPT QuantumSpreadPT.ZG QuantumSpreadPT.ZQ

theorem solution (S p q r : Int)
    (hS : 0 ≤ S) (hp0 : 0 ≤ p) (hpS : p ≤ S)
    (hq0 : 0 ≤ q) (hqS : q ≤ S) (hr0 : 0 ≤ r) (hrS : r ≤ S) :
    let S2 := S * S
    let p2 := p * p
    let q2 := q * q
    let r2 := r * r
    S2 * S2 * (p2 + q2 + r2) ≤ 2 * S2 * S2 * S2 + p2 * q2 * r2 := by
  dsimp only
  have hp2 : p * p ≤ S * S := Int.mul_le_mul hpS hpS hp0 hS
  have hq2 : q * q ≤ S * S := Int.mul_le_mul hqS hqS hq0 hS
  have hr2 : r * r ≤ S * S := Int.mul_le_mul hrS hrS hr0 hS
  have hp2_nn : 0 ≤ p * p := Int.mul_nonneg hp0 hp0
  have hq2_nn : 0 ≤ q * q := Int.mul_nonneg hq0 hq0
  have hS2_nn : 0 ≤ S * S := Int.mul_nonneg hS hS
  have hpq2 : (p * p) * (q * q) ≤ (S * S) * (S * S) :=
    Int.mul_le_mul hp2 hq2 hq2_nn hS2_nn
  have hA : 0 ≤ (S * S - p * p) * (S * S - q * q) :=
    Int.mul_nonneg (by omega) (by omega)
  have hB : 0 ≤ (S * S * (S * S) - p * p * (q * q)) * (S * S - r * r) :=
    Int.mul_nonneg (by omega) (by omega)
  -- Multiply hA by S*S >= 0 and add hB:
  have hAS : 0 ≤ (S * S) * ((S * S - p * p) * (S * S - q * q)) :=
    Int.mul_nonneg hS2_nn hA
  generalize S * S = A at *
  generalize p * p = P at *
  generalize q * q = Q at *
  generalize r * r = R at *
  -- Exact identity: A*(A - P)*(A - Q) + (A*A - P*Q)*(A - R) = 2*A*A*A + P*Q*R - A*A*(P + Q + R)!
  have hId :
      A * ((A - P) * (A - Q)) + (A * A - P * Q) * (A - R)
      = 2 * A * A * A + P * Q * R - A * A * (P + Q + R) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub,
        Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : A * (A * A) = A * A * A := (Int.mul_assoc A A A).symm
    have e2 : A * (A * Q) = A * A * Q := (Int.mul_assoc A A Q).symm
    have e3 : A * (P * A) = A * A * P := by
      rw [Int.mul_comm P A, ← Int.mul_assoc A A P]
    have e4 : A * (P * Q) = P * Q * A := Int.mul_comm A (P * Q)
    have e5 : 2 * A * A * A = 2 * (A * A * A) := by
      rw [Int.mul_assoc 2 A A, Int.mul_assoc 2 (A * A) A]
    omega
  omega
