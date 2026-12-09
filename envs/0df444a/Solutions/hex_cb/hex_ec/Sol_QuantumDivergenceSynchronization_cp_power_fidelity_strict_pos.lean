-- Prove2me | solution 1 for QuantumDivergenceSynchronization.cp_power_fidelity_strict_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:43:50.422298+00:00
-- url     : https://prove2.me/submissions/ef4bc139-e40a-4986-9c65-89f1008ad490

import Theorems.hex_26.hex_c4.Thm_QuantumDivergenceSynchronization_mul_pos_of_pos

open QuantumDivergenceSynchronization

theorem solution (D U M N : Int)
    (hU : 0 < U) (hUD : U < D) (hM : 0 < M) (hN : 0 < N) :
    (2 * M + 2 * N - 2 * M) * D - 2 * N * U = 2 * (N * (D - U)) ∧
    0 < 2 * (N * (D - U)) := by
  have hid : (2 * M + 2 * N - 2 * M) * D - 2 * N * U = 2 * (N * (D - U)) := by
    simp only [Int.mul_sub]
    have h1 : 2 * M + 2 * N - 2 * M = 2 * N := by omega
    rw [h1, Int.mul_assoc 2 N D, Int.mul_assoc 2 N U]
  have hpos : 0 < N * (D - U) := mul_pos_of_pos N (D - U) hN (by omega)
  have _ := hU; have _ := hM
  exact ⟨hid, by omega⟩
