-- Prove2me | solution 1 for NonCommutativeEvolutionaryDynamics.odd_death_valley_and_melting_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:51:44.784848+00:00
-- url     : https://prove2.me/submissions/9ab508d2-bba5-483d-b783-a37b977575a5

import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES

open NonCommutativeEvolutionaryDynamics

theorem solution (m : Nat) :
    (m = 0 → m * (3 * m + 2) = 0) ∧
    (1 ≤ m → 0 < m * (3 * m + 2)) ∧
    0 < (m + 1) * (m + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hm; subst hm; decide
  · intro hm; exact Nat.mul_pos (by omega) (by omega)
  · exact Nat.mul_pos (by omega) (by omega)
