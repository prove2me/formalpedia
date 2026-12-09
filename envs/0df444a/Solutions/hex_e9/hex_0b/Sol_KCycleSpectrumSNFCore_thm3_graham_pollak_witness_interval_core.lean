-- Prove2me | solution 1 for KCycleSpectrumSNFCore.thm3_graham_pollak_witness_interval_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:24:02.251558+00:00
-- url     : https://prove2.me/submissions/ac54b1f9-f9aa-4daf-8437-112a896ee55a

import Definitions.hex_d5.hex_33.Def_KCycleSpectrumSNFCore_82Y85R

open KCycleSpectrumSNFCore

theorem solution (k m : Nat) :
    (k ≥ 5 → 2 * 2 * k < 3 * (2 * (k - 1)) ∧ 3 * k < 2 * 2 * k ∧
             2 * 2 * k + 2 < 3 * (2 * (k - 1)) ∧ 3 * k < 2 * 2 * k + 2) ∧
    (k ≥ 5 → 2 * 3 * k < 5 * (2 * (k - 1)) ∧ 5 * k < 2 * 3 * k ∧
             2 * 3 * k + 2 < 5 * (2 * (k - 1)) ∧ 5 * k < 2 * 3 * k + 2) ∧
    (k ≥ 5 → m ≥ 4 → 4 * (k - 1) < m * (k - 2) * 2) ∧
    (k ≥ 3 → 2 * 2 * k + 1 < 3 * (2 * k - 1) ∧ 3 * k < 2 * 2 * k + 1) ∧
    (k ≥ 3 → m ≥ 3 → 2 * m * k + 1 + 2 * (2 * k - 1) < 2 * m * (2 * k - 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hk; exact ⟨by omega, by omega, by omega, by omega⟩
  · intro hk; exact ⟨by omega, by omega, by omega, by omega⟩
  · intro hk hm
    have h2 : 4 * (k - 2) ≤ m * (k - 2) := Nat.mul_le_mul_right (k - 2) hm
    have h3 : 2 * (4 * (k - 2)) ≤ m * (k - 2) * 2 := by
      rw [Nat.mul_comm (m * (k - 2)) 2]
      exact Nat.mul_le_mul_left 2 h2
    omega
  · intro hk; exact ⟨by omega, by omega⟩
  · intro hk hm
    have hA : 2 * m * (2 * k - 1) + 2 * m = 4 * m * k := by
      have h1 : 2 * k - 1 + 1 = 2 * k := by omega
      calc 2 * m * (2 * k - 1) + 2 * m
          = 2 * m * (2 * k - 1) + 2 * m * 1 := by rw [Nat.mul_one]
        _ = 2 * m * (2 * k - 1 + 1) := (Nat.mul_add (2 * m) (2 * k - 1) 1).symm
        _ = 2 * m * (2 * k) := by rw [h1]
        _ = (2 * m * 2) * k := (Nat.mul_assoc (2 * m) 2 k).symm
        _ = (2 * 2 * m) * k := by rw [Nat.mul_right_comm 2 m 2]
        _ = 4 * m * k := rfl
    have hB : 6 * (k - 1) ≤ 2 * m * (k - 1) :=
      Nat.mul_le_mul_right (k - 1) (by omega)
    have hC : 2 * m * (k - 1) + 2 * m = 2 * m * k := by
      have h1 : k - 1 + 1 = k := by omega
      calc 2 * m * (k - 1) + 2 * m
          = 2 * m * (k - 1) + 2 * m * 1 := by rw [Nat.mul_one]
        _ = 2 * m * (k - 1 + 1) := (Nat.mul_add (2 * m) (k - 1) 1).symm
        _ = 2 * m * k := by rw [h1]
    have hE : 4 * m * k = 2 * m * k + 2 * m * k := by
      calc 4 * m * k = (2 + 2) * m * k := rfl
        _ = (2 * m + 2 * m) * k := by rw [Nat.add_mul]
        _ = 2 * m * k + 2 * m * k := Nat.add_mul _ _ _
    omega
