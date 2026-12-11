-- Prove2me | solution 1 for ForestMassGapCerts.crossover_d_ge_4_star_beats_forest
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:48:48.974702+00:00
-- url     : https://prove2.me/submissions/b57f698b-fd2f-42e1-a37c-943b0bee4dac

import Definitions.hex_5d.hex_eb.Def_ForestMassGapCerts_9NGAYK

open ForestMassGapCerts

theorem solution (d : Nat) (hd : d >= 4) :
    starContracts d 1 (6 * d - 12) := by
  unfold starContracts
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 4 := ⟨d - 4, by omega⟩
  have h1 : 4 * (k + 4) - 6 = 4 * k + 10 := by omega
  have h2 : 6 * (k + 4) - 12 = 6 * k + 12 := by omega
  have h3 : k + 4 - 1 = k + 3 := by omega
  rw [h1, h2, h3]
  have hL : (4 * k + 10) * 1 * (6 * k + 12) + 4 * (k + 3) * 1 * 1
            = 24 * (k * k) + 112 * k + 132 := by
    have hk : 4 * k * (6 * k) = 24 * (k * k) := by
      calc 4 * k * (6 * k) = 4 * (k * (6 * k)) := Nat.mul_assoc 4 k (6 * k)
        _ = 4 * (6 * (k * k)) := by rw [Nat.mul_left_comm k 6 k]
        _ = (4 * 6) * (k * k) := (Nat.mul_assoc 4 6 (k * k)).symm
        _ = 24 * (k * k) := rfl
    simp only [Nat.mul_one, Nat.mul_add, Nat.add_mul]
    rw [hk]
    have h4k12 : 4 * k * 12 = 48 * k := by
      rw [Nat.mul_comm (4 * k) 12, ← Nat.mul_assoc]
    have h106k : 10 * (6 * k) = 60 * k := by rw [← Nat.mul_assoc]
    rw [h4k12, h106k]
    omega
  have hR : (6 * k + 12) * (6 * k + 12) = 36 * (k * k) + 144 * k + 144 := by
    have hk : 6 * k * (6 * k) = 36 * (k * k) := by
      calc 6 * k * (6 * k) = 6 * (k * (6 * k)) := Nat.mul_assoc 6 k (6 * k)
        _ = 6 * (6 * (k * k)) := by rw [Nat.mul_left_comm k 6 k]
        _ = (6 * 6) * (k * k) := (Nat.mul_assoc 6 6 (k * k)).symm
        _ = 36 * (k * k) := rfl
    simp only [Nat.mul_add, Nat.add_mul]
    rw [hk]
    have h6k12 : 6 * k * 12 = 72 * k := by
      rw [Nat.mul_comm (6 * k) 12, ← Nat.mul_assoc]
    have h126k : 12 * (6 * k) = 72 * k := by rw [← Nat.mul_assoc]
    rw [h6k12, h126k]
    omega
  rw [hL, hR]
  have hsq : 24 * (k * k) <= 36 * (k * k) :=
    Nat.mul_le_mul_right (k * k) (by decide : 24 <= 36)
  omega
