-- Prove2me | solution 1 for QuantumKineticProofreading.T01_eq_no_free_fidelity_N1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:35:46.115831+00:00
-- url     : https://prove2.me/submissions/60b1af4e-2c1f-4059-89af-7475f8b450be

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading

theorem solution (f Om g gphi : Int) :
    n1Num f Om g gphi 1 = f * n1Den f Om g gphi 1 := by
  unfold n1Num n1Den
  have h1 : (1 : Int) + 1 = 2 := rfl
  simp only [h1, Int.one_mul]
  have hL : 2 * (Om * Om) * (f * f) * 2 = 4 * (Om * Om) * (f * f) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm, Int.reduceMul]
  have hR : 2 * (Om * Om) * 2 = 4 * (Om * Om) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm, Int.reduceMul]
  rw [hL, hR]
  have hswap : 4 * (Om * Om) + g * gphi + g * g = 4 * (Om * Om) + g * g + g * gphi := by omega
  rw [hswap]
  rw [Int.mul_assoc, Int.mul_comm (4 * (Om * Om) + g * g + g * gphi)
        (4 * (Om * Om) * (f * f) + f * g * gphi + g * g), ← Int.mul_assoc]
