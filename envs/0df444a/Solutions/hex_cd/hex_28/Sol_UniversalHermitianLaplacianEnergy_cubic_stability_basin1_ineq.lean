-- Prove2me | solution 1 for UniversalHermitianLaplacianEnergy.cubic_stability_basin1_ineq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:50:57.87832+00:00
-- url     : https://prove2.me/submissions/43b04782-c3b8-4c73-99e3-e59212af5064

import Theorems.hex_d5.hex_41.Thm_UniversalHermitianLaplacianEnergy_cubic_stability_basin1_identity
import Theorems.hex_42.hex_66.Thm_UniversalHermitianLaplacianEnergy_sq_nonneg

open UniversalHermitianLaplacianEnergy

theorem solution (n k : Int) (hn : 0 <= n) (hk : 2 * k <= n) :
    5 * n * ((3 * k - n) * (3 * k - n)) <=
      2 * (4 * (n * (n * n)) - 27 * (k * ((n - k) * (n - k)))) ∧
    27 * (k * ((n - k) * (n - k))) <= 4 * (n * (n * n)) := by
  have hid := cubic_stability_basin1_identity n k
  have hsq : 0 <= (3 * k - n) * (3 * k - n) := sq_nonneg (3 * k - n)
  have hlin : 5 * n <= 2 * (4 * n - 3 * k) := by omega
  have hmul : 5 * n * ((3 * k - n) * (3 * k - n)) <=
      2 * (4 * n - 3 * k) * ((3 * k - n) * (3 * k - n)) :=
    Int.mul_le_mul_of_nonneg_right hlin hsq
  have hcomm : 2 * (4 * n - 3 * k) * ((3 * k - n) * (3 * k - n)) =
      2 * (((3 * k - n) * (3 * k - n)) * (4 * n - 3 * k)) := by
    rw [Int.mul_assoc 2 (4 * n - 3 * k) _, Int.mul_comm (4 * n - 3 * k) _]
  have hnonneg : 0 <= ((3 * k - n) * (3 * k - n)) * (4 * n - 3 * k) :=
    Int.mul_nonneg hsq (by omega)
  exact ⟨by omega, by omega⟩
