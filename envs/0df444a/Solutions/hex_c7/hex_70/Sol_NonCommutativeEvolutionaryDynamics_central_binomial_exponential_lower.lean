-- Prove2me | solution 1 for NonCommutativeEvolutionaryDynamics.central_binomial_exponential_lower
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:51:16.89215+00:00
-- url     : https://prove2.me/submissions/7a3654d2-5594-4582-bdb8-468af33c5474

import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES
import Theorems.hex_c6.hex_84.Thm_NonCommutativeEvolutionaryDynamics_even_odd_central_binom_bridge

open NonCommutativeEvolutionaryDynamics

theorem solution (m : Nat) : 2 ^ m ≤ binom (2 * m) m := by
  induction m with
  | zero => decide
  | succ k ih =>
      have hbridge := even_odd_central_binom_bridge (k + 1) (by omega)
      have hsub1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      have hsub2 : (k + 1) - 1 = k := by omega
      rw [hsub1, hsub2] at hbridge
      have hge : binom (2 * k) k ≤ binom (2 * k + 1) k := by
        cases k with
        | zero => decide
        | succ j =>
            have hstep : binom (2 * (j + 1) + 1) (j + 1)
                = binom (2 * (j + 1)) j + binom (2 * (j + 1)) (j + 1) := rfl
            omega
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm]
      omega
