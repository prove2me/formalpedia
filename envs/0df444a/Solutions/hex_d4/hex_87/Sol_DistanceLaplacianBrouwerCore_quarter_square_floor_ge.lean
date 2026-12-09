-- Prove2me | solution 1 for DistanceLaplacianBrouwerCore.quarter_square_floor_ge
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:02:12.590338+00:00
-- url     : https://prove2.me/submissions/9d2d95a4-ded9-4e75-b20d-0ce5383fc9bc

import Definitions.hex_5c.hex_c9.Def_DistanceLaplacianBrouwerCore_9JRBJD

open DistanceLaplacianBrouwerCore

theorem solution (D : Nat) : D * D ≤ 4 * ((D + 1) * (D + 1) / 4) := by
  have hmod : (D + 1) * (D + 1) % 4 ≤ 1 := by
    let k := (D + 1) / 2
    have hpar : D + 1 = 2 * k ∨ D + 1 = 2 * k + 1 := by omega
    rcases hpar with hk | hk
    · rw [hk]
      have h4 : (2 * k) * (2 * k) = 4 * (k * k) := by
        calc (2 * k) * (2 * k) = 2 * (k * (2 * k)) := Nat.mul_assoc _ _ _
          _ = 2 * (2 * (k * k)) := by rw [Nat.mul_left_comm k 2 k]
          _ = 4 * (k * k) := (Nat.mul_assoc 2 2 _).symm
      rw [h4]; omega
    · rw [hk]
      have h4 : (2 * k + 1) * (2 * k + 1) = 4 * (k * k + k) + 1 := by
        have h2k : (2 * k) * (2 * k) = 4 * (k * k) := by
          calc (2 * k) * (2 * k) = 2 * (k * (2 * k)) := Nat.mul_assoc _ _ _
            _ = 2 * (2 * (k * k)) := by rw [Nat.mul_left_comm k 2 k]
            _ = 4 * (k * k) := (Nat.mul_assoc 2 2 _).symm
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, h2k]
        omega
      rw [h4]; omega
  have hdiv : 4 * ((D + 1) * (D + 1) / 4) + (D + 1) * (D + 1) % 4 = (D + 1) * (D + 1) :=
    Nat.div_add_mod ((D + 1) * (D + 1)) 4
  have hsq : (D + 1) * (D + 1) = D * D + 2 * D + 1 := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega
  omega
