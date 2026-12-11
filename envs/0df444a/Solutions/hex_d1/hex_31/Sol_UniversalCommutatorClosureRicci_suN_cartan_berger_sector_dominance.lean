-- Prove2me | solution 1 for UniversalCommutatorClosureRicci.suN_cartan_berger_sector_dominance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:31:41.568122+00:00
-- url     : https://prove2.me/submissions/3ef5acce-97d8-46ae-be83-501c226b50f3

import Definitions.hex_8f.hex_af.Def_UniversalCommutatorClosureRicci_8MPV18
import Theorems.hex_5e.hex_61.Thm_UniversalCommutatorClosureRicci_sq_nonneg

open UniversalCommutatorClosureRicci

theorem solution (N lam : Int) (hN : 3 ≤ N) (hlam : 0 < lam) :
    (N + 2 < 4 * lam + (3 * N - 4)) ∧
    (N + 2 < 3 * N) ∧
    ((N + 2) * lam < 3 * lam * lam + 2 * (N - 1) * lam + (N - 1)) := by
  refine ⟨by omega, by omega, ?_⟩
  have hsq := sq_nonneg (6 * lam - 1)
  have hN3 : 0 ≤ (N - 3) * (lam + 1) := Int.mul_nonneg (by omega) (by omega)
  have hid : 12 * (3 * lam * lam + 2 * (N - 1) * lam + (N - 1) - (N + 2) * lam) =
      (6 * lam - 1) * (6 * lam - 1) + 23 + 12 * ((N - 3) * (lam + 1)) := by grind
  omega
