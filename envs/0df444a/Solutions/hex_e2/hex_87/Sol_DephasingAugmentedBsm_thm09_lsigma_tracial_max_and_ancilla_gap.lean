-- Prove2me | solution 1 for DephasingAugmentedBsm.thm09_lsigma_tracial_max_and_ancilla_gap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:06:15.142734+00:00
-- url     : https://prove2.me/submissions/9886f1e5-bdd4-445b-8829-0c2553b256d1

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2
import Theorems.hex_7d.hex_46.Thm_DephasingAugmentedBsm_int_mul_nonneg
import Theorems.hex_67.hex_1c.Thm_DephasingAugmentedBsm_int_mul_pos

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem solution (N : Int) (hN : 2 ≤ N) :
    0 < N ^ 2 - N - 1 ∧ 0 < N ^ 2 * (N + 1) := by
  have h1 : N ^ 2 - N - 1 = (N - 2) * (N + 1) + 1 := by grind
  have h2 : 0 ≤ (N - 2) * (N + 1) := int_mul_nonneg (by omega) (by omega)
  have hN2 : 0 < N * N := int_mul_pos (by omega) (by omega)
  have hN2eq : N ^ 2 = N * N := by grind
  exact ⟨by omega, by rw [hN2eq]; exact int_mul_pos hN2 (by omega)⟩
