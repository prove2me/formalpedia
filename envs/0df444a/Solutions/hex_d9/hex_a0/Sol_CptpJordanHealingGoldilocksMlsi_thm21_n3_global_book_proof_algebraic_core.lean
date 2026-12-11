-- Prove2me | solution 1 for CptpJordanHealingGoldilocksMlsi.thm21_n3_global_book_proof_algebraic_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:05:04.770581+00:00
-- url     : https://prove2.me/submissions/939adc8a-0e22-4375-976b-5f681d7e5fd3

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution (k m : Int) (hk : k ≥ 0) (hm : m ≥ 1) :
    (2 * k + 3) * (2 * k + 2) ≥ 6 * (k + 1) ∧
    (k ≥ 1 → 4 * k * (k - 1) ≥ 0) ∧
    11 * m - 8 ≥ 3 ∧
    3 * 4 * 3 + 7 * 16 * 5 = 596 := by
  refine ⟨?_, ?_, by omega, by decide⟩
  · have hsq : k * k ≥ 0 := Int.mul_nonneg hk hk
    grind
  · intro hk1
    exact Int.mul_nonneg (by omega) (by omega)
