-- Prove2me | solution 1 for YMPolyakovPhase.chebyshev_quad_sum_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:03:44.29535+00:00
-- url     : https://prove2.me/submissions/359c64e8-ce22-48ac-9d1e-244f805b4864

import Definitions.hex_0e.hex_4e.Def_PolyakovPhaseCerts_8RE990

open YMPolyakovPhase

theorem solution (k : Nat) : 3 * symSqRec k = k * (k * k - 1) := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | n + 2 =>
    have ih := solution n
    simp only [symSqRec]
    have hmul : 3 * (symSqRec n + 2 * (n + 1) * (n + 1)) =
        3 * symSqRec n + 6 * (n + 1) * (n + 1) := by
      rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
    rw [hmul, ih]
    cases n with
    | zero => rfl
    | succ m =>
      have hL : (m + 1) * ((m + 1) * (m + 1) - 1) + 6 * (m + 2) * (m + 2) =
                m * m * m + 9 * m * m + 26 * m + 24 := by
        have ha : (m + 1) * (m + 1) - 1 = m * m + 2 * m := by
          have : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
            rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
          omega
        rw [ha]
        have hb : (m + 1) * (m * m + 2 * m) = m * m * m + 3 * (m * m) + 2 * m := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, ← Nat.mul_assoc m m m]
          have : m * (2 * m) = 2 * (m * m) := by
            rw [← Nat.mul_assoc, Nat.mul_comm m 2, Nat.mul_assoc]
          omega
        have hc : 6 * (m + 2) * (m + 2) = 6 * (m * m) + 24 * m + 24 := by
          rw [Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.add_mul]
          have : 6 * m * m = 6 * (m * m) := Nat.mul_assoc 6 m m
          omega
        have hd : 9 * m * m = 9 * (m * m) := Nat.mul_assoc 9 m m
        rw [hb, hc, hd]; omega
      have hR : (m + 3) * ((m + 3) * (m + 3) - 1) =
                m * m * m + 9 * m * m + 26 * m + 24 := by
        have ha : (m + 3) * (m + 3) - 1 = m * m + 6 * m + 8 := by
          have : (m + 3) * (m + 3) = m * m + 6 * m + 9 := by
            rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
          omega
        rw [ha]
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc m m m]
        have h6 : m * (6 * m) = 6 * (m * m) := by
          rw [← Nat.mul_assoc, Nat.mul_comm m 6, Nat.mul_assoc]
        have h9 : 9 * m * m = 9 * (m * m) := Nat.mul_assoc 9 m m
        omega
      rw [hL, hR]
