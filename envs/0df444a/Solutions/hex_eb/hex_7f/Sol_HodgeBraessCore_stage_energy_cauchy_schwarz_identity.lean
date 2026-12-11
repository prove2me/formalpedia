-- Prove2me | solution 1 for HodgeBraessCore.stage_energy_cauchy_schwarz_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:58:44.651011+00:00
-- url     : https://prove2.me/submissions/5672c8fc-b795-4c41-a148-5e04ecf3523a

import Definitions.hex_3e.hex_58.Def_HodgeBraessCore_8YFBTZ
import Theorems.hex_f4.hex_5f.Thm_HodgeBraessCore_sq_nonneg

open HodgeBraessCore

theorem solution (p q : Int) :
    30 * ((p + q) * (p + q)) - 5 * (p * p) + 6 * (q * q) =
    (5 * p + 6 * q) * (5 * p + 6 * q) ∧
    0 ≤ 30 * ((p + q) * (p + q)) - 5 * (p * p) + 6 * (q * q) := by
  have heq : 30 * ((p + q) * (p + q)) - 5 * (p * p) + 6 * (q * q) =
      (5 * p + 6 * q) * (5 * p + 6 * q) := by
    have h1 : (p + q) * (p + q) = p * p + 2 * (p * q) + q * q := by
      simp only [Int.add_mul, Int.mul_add]; rw [Int.mul_comm q p]; omega
    have h2 : (5 * p + 6 * q) * (5 * p + 6 * q) = 25 * (p * p) + 60 * (p * q) + 36 * (q * q) := by
      simp only [Int.add_mul, Int.mul_add]
      have a1 : 5 * p * (5 * p) = 25 * (p * p) := by
        calc 5 * p * (5 * p) = 5 * (p * (5 * p)) := by rw [Int.mul_assoc]
          _ = 5 * (5 * (p * p)) := by rw [← Int.mul_assoc p 5 p, Int.mul_comm p 5, Int.mul_assoc]
          _ = 25 * (p * p) := by rw [← Int.mul_assoc]; rfl
      have a2 : 5 * p * (6 * q) = 30 * (p * q) := by
        calc 5 * p * (6 * q) = 5 * (p * (6 * q)) := by rw [Int.mul_assoc]
          _ = 5 * (6 * (p * q)) := by rw [← Int.mul_assoc p 6 q, Int.mul_comm p 6, Int.mul_assoc]
          _ = 30 * (p * q) := by rw [← Int.mul_assoc]; rfl
      have a3 : 6 * q * (5 * p) = 30 * (p * q) := by
        rw [Int.mul_comm (6 * q) (5 * p), a2]
      have a4 : 6 * q * (6 * q) = 36 * (q * q) := by
        calc 6 * q * (6 * q) = 6 * (q * (6 * q)) := by rw [Int.mul_assoc]
          _ = 6 * (6 * (q * q)) := by rw [← Int.mul_assoc q 6 q, Int.mul_comm q 6, Int.mul_assoc]
          _ = 36 * (q * q) := by rw [← Int.mul_assoc]; rfl
      rw [a1, a2, a3, a4]; omega
    rw [h1, h2]
    simp only [Int.mul_add]
    have b1 : 30 * (2 * (p * q)) = 60 * (p * q) := by rw [← Int.mul_assoc]; rfl
    rw [b1]; omega
  exact ⟨heq, by rw [heq]; exact sq_nonneg _⟩
