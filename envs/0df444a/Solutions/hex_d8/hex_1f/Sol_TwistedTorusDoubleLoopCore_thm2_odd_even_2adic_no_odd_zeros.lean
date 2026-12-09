-- Prove2me | solution 1 for TwistedTorusDoubleLoopCore.thm2_odd_even_2adic_no_odd_zeros
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:37:51.516599+00:00
-- url     : https://prove2.me/submissions/4c680e6f-56b8-4cb2-8063-658a68fda4df

import Definitions.hex_57.hex_29.Def_TwistedTorusDoubleLoopCore_84ERQW

open TwistedTorusDoubleLoopCore

theorem solution (p r u k : Nat) (hr : 1 ≤ r) :
    (2 * u + 1) * (2 * r - 2) ≠ (2 * k + 1) * (2 * p + 1) * (2 * r) := by
  intro hEq
  have hOddProd : ((2 * k + 1) * (2 * p + 1)) % 2 = 1 := by
    have : (2 * k + 1) * (2 * p + 1) = 2 * (2 * k * p + k + p) + 1 := by
      have c1 : (2 * k) * (2 * p) = 4 * (k * p) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm k 2 p, ← Nat.mul_assoc]
      have c2 : 2 * k * p = 2 * (k * p) := Nat.mul_assoc 2 k p
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, c1]
      omega
    omega
  let A := (2 * k + 1) * (2 * p + 1)
  have hEqA : (2 * u + 1) * (2 * r - 2) = A * (2 * r) := hEq
  have h2r : 2 * r - 2 = 2 * (r - 1) := by omega
  rw [h2r] at hEqA
  have hDiv2 : (2 * u + 1) * (r - 1) = A * r := by
    have hL : (2 * u + 1) * (2 * (r - 1)) = 2 * ((2 * u + 1) * (r - 1)) := by
      rw [Nat.mul_left_comm]
    have hR : A * (2 * r) = 2 * (A * r) := by
      rw [Nat.mul_left_comm]
    omega
  have hLHS_mod : ((2 * u + 1) * (r - 1)) % 2 = (r - 1) % 2 := by
    have : (2 * u + 1) * (r - 1) = 2 * (u * (r - 1)) + (r - 1) := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
    omega
  have hRHS_mod : (A * r) % 2 = r % 2 := by
    have hA_mod : A % 2 = 1 := hOddProd
    have hA : A = 2 * (A / 2) + 1 := by omega
    have : A * r = 2 * ((A / 2) * r) + r := by
      conv => lhs; rw [hA]
      rw [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
    omega
  omega
