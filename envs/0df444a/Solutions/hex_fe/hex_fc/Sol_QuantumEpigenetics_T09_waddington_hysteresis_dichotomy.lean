-- Prove2me | solution 1 for QuantumEpigenetics.T09_waddington_hysteresis_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:01:03.588876+00:00
-- url     : https://prove2.me/submissions/715f7271-9ba5-476b-9a44-0ac9cce02067

import Theorems.hex_e7.hex_be.Thm_QuantumEpigenetics_sq_pos_of_ne_zero

open QuantumEpigenetics

theorem solution (d : Int) (_hd : 2 ≤ d) :
    (d = 2 → (d - 2) * (d - 2) = 0) ∧ (3 ≤ d → 0 < (d - 2) * (d - 2)) := by
  refine ⟨fun h => by subst h; rfl, fun h => sq_pos_of_ne_zero (d - 2) (by omega)⟩
