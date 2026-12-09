-- Prove2me | solution 1 for QuantumLaplacianEnergy.thm3_finite_k_linear_breakdown
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:56:23.139185+00:00
-- url     : https://prove2.me/submissions/f88783a1-8583-4b3d-bec6-dd1125512ccf

import Definitions.hex_d5.hex_06.Def_QuantumLaplacianEnergyCore_8DDSZ5
import Theorems.hex_f2.hex_98.Thm_QuantumLaplacianEnergy_int_sq_nonneg

open QuantumLaplacianEnergy QuantumLaplacianEnergy.ZGauss

theorem solution (k : Int) :
    (k ≥ 5 → (6 * (k * k) + 3 * k + 2) * (6 * (k * k) + 3 * k + 2) <
             9 * (k * k) * (4 * (k * k) + 5 * k)) ∧
    (k ≥ 7 → (24 * (k * k) + 15 * k - 10) * (24 * (k * k) + 15 * k - 10) <
             144 * (k * k) * (4 * (k * k) + 5 * k)) := by
  have kk_kk : ∀ a b : Int, (a * (k * k)) * (b * (k * k)) = (a * b) * (k * k * (k * k)) := by
    intro a b
    rw [Int.mul_assoc, Int.mul_left_comm (k * k) b (k * k), ← Int.mul_assoc]
  have kk_k : ∀ a b : Int, (a * (k * k)) * (b * k) = (a * b) * (k * k * k) := by
    intro a b
    rw [Int.mul_assoc, Int.mul_left_comm (k * k) b k, ← Int.mul_assoc]
  have k_kk : ∀ a b : Int, (a * k) * (b * (k * k)) = (a * b) * (k * k * k) := by
    intro a b
    rw [Int.mul_assoc, Int.mul_left_comm k b (k * k), ← Int.mul_assoc, Int.mul_comm k (k * k)]
  have k_k : ∀ a b : Int, (a * k) * (b * k) = (a * b) * (k * k) := by
    intro a b
    rw [Int.mul_assoc, Int.mul_left_comm k b k, ← Int.mul_assoc]
  constructor
  · intro hk
    have lhs : 9 * (k * k) * (4 * (k * k) + 5 * k) =
        36 * (k * k * (k * k)) + 45 * (k * k * k) := by
      rw [Int.mul_add, kk_kk, kk_k]; rfl
    have rhs : (6 * (k * k) + 3 * k + 2) * (6 * (k * k) + 3 * k + 2) =
        36 * (k * k * (k * k)) + 36 * (k * k * k) + 33 * (k * k) + 12 * k + 4 := by
      rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
          Int.mul_add, Int.mul_add, kk_kk, kk_k, k_kk, k_k 3 3]
      have m1 : 6 * (k * k) * 2 = 12 * (k * k) := by rw [Int.mul_comm, ← Int.mul_assoc]; rfl
      have m2 : 2 * (6 * (k * k)) = 12 * (k * k) := by rw [← Int.mul_assoc]; rfl
      rw [m1, m2]; omega
    have hfact : 9 * (k * k * k) - 33 * (k * k) - 12 * k - 4 =
        ((9 * k - 33) * k - 12) * k - 4 := by
      rw [Int.sub_mul, Int.sub_mul, Int.sub_mul,
          Int.mul_assoc 9 k k, Int.mul_assoc 9 (k * k) k, Int.mul_assoc 33 k k]
    have h1 : 12 ≤ 9 * k - 33 := by omega
    have h2 : 60 ≤ (9 * k - 33) * k := by
      have := Int.mul_le_mul_of_nonneg_right h1 (by omega : 0 ≤ k)
      omega
    have h3 : 48 ≤ (9 * k - 33) * k - 12 := by omega
    have h4 : 240 ≤ ((9 * k - 33) * k - 12) * k := by
      have := Int.mul_le_mul_of_nonneg_right h3 (by omega : 0 ≤ k)
      omega
    rw [lhs, rhs]; omega
  · intro hk
    have lhs : 144 * (k * k) * (4 * (k * k) + 5 * k) =
        576 * (k * k * (k * k)) + 720 * (k * k * k) := by
      rw [Int.mul_add, kk_kk, kk_k]; rfl
    have rhs : (24 * (k * k) + 15 * k - 10) * (24 * (k * k) + 15 * k - 10) =
        576 * (k * k * (k * k)) + 720 * (k * k * k) - 255 * (k * k) - 300 * k + 100 := by
      rw [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub,
          Int.mul_add, Int.mul_add, Int.mul_add, kk_kk, kk_k, k_kk, k_k 15 15]
      have m1 : 24 * (k * k) * 10 = 240 * (k * k) := by rw [Int.mul_comm, ← Int.mul_assoc]; rfl
      have m2 : 10 * (24 * (k * k)) = 240 * (k * k) := by rw [← Int.mul_assoc]; rfl
      rw [m1, m2]; omega
    have hsq : 0 ≤ k * k := int_sq_nonneg k
    rw [lhs, rhs]; omega
