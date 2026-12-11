-- Prove2me | solution 2 for OV96.heyfron_two_column_factor_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:18:00.817756+00:00
-- url     : https://prove2.me/submissions/9ae55b03-823a-4c27-964d-9437f3376d5d

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6

open OV96

theorem solution (n : Int) :
    -- 1. Normalized Heyfron ratio identity: (n(n-3)/2) * (2(n-1)/n) = (n-3)(n-1)
    (n * (n - 3) * (2 * (n - 1)) = 2 * n * ((n - 3) * (n - 1))) ∧
    -- 2. Dimension balance: C(n, 2) - n(n - 2) + n(n - 3)/2 = 0 (doubled)
    (n * (n - 1) - 2 * n * (n - 2) + n * (n - 3) = 0) ∧
    -- 3. Single-index star sum identity: n + (n - 4) = 2 * (n - 2)
    (n + (n - 4) = 2 * (n - 2)) := by
  have h1 : n * (n - 3) * (2 * (n - 1)) = 2 * n * ((n - 3) * (n - 1)) := by
    calc n * (n - 3) * (2 * (n - 1))
        = (n * (n - 3) * 2) * (n - 1) := by rw [← Int.mul_assoc]
      _ = (2 * (n * (n - 3))) * (n - 1) := by rw [Int.mul_comm (n * (n - 3)) 2]
      _ = (2 * n * (n - 3)) * (n - 1) := by rw [← Int.mul_assoc 2 n (n - 3)]
      _ = 2 * n * ((n - 3) * (n - 1)) := by rw [Int.mul_assoc]
  have h2 : n * (n - 1) - 2 * n * (n - 2) + n * (n - 3) = 0 := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have e1 : 2 * n * n = 2 * (n * n) := by rw [Int.mul_assoc]
    have e2 : 2 * n * 2 = 4 * n := by
      calc 2 * n * 2 = 2 * (2 * n) := by rw [Int.mul_comm]
        _ = 2 * 2 * n := by rw [← Int.mul_assoc]
        _ = 4 * n := by rfl
    have e3 : n * 3 = 3 * n := Int.mul_comm n 3
    have e4 : n * 1 = n := Int.mul_one n
    omega
  exact ⟨h1, h2, by omega⟩
