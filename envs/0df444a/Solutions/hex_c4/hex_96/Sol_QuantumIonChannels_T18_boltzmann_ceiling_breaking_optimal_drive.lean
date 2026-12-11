-- Prove2me | solution 1 for QuantumIonChannels.T18_boltzmann_ceiling_breaking_optimal_drive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:18:58.553778+00:00
-- url     : https://prove2.me/submissions/d078d552-77a3-41b7-af0c-bb37be0fd301

theorem solution (A_num D : Int) (hD : D > 0) (hA : A_num > 0) :
    (2 * A_num < 3 * D → 12 * (A_num * A_num) < 27 * (D * D)) ∧
    (2 * A_num ≥ 3 * D → 12 * (A_num * A_num) ≥ 27 * (D * D)) := by
  have h4 : (2 * A_num) * (2 * A_num) = 4 * (A_num * A_num) := by
    have : (2 : Int) * 2 = 4 := rfl
    calc (2 * A_num) * (2 * A_num) = (2 * 2) * (A_num * A_num) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = 4 * (A_num * A_num) := by rw [this]
  have h9 : (3 * D) * (3 * D) = 9 * (D * D) := by
    have : (3 : Int) * 3 = 9 := rfl
    calc (3 * D) * (3 * D) = (3 * 3) * (D * D) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = 9 * (D * D) := by rw [this]
  refine ⟨?_, ?_⟩
  · intro hlt
    have hsub : (3 * D - 2 * A_num) * (3 * D + 2 * A_num) > 0 :=
      Int.mul_pos (by omega) (by omega)
    have hexp : (3 * D - 2 * A_num) * (3 * D + 2 * A_num) = (3 * D) * (3 * D) - (2 * A_num) * (2 * A_num) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm (2 * A_num) (3 * D)]
      omega
    rw [h4, h9] at hexp
    omega
  · intro hge
    have hsub : (2 * A_num - 3 * D) * (2 * A_num + 3 * D) ≥ 0 :=
      Int.mul_nonneg (by omega) (by omega)
    have hexp : (2 * A_num - 3 * D) * (2 * A_num + 3 * D) = (2 * A_num) * (2 * A_num) - (3 * D) * (3 * D) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm (3 * D) (2 * A_num)]
      omega
    rw [h4, h9] at hexp
    omega
