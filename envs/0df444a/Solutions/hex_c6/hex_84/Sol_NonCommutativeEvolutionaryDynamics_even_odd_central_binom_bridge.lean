-- Prove2me | solution 1 for NonCommutativeEvolutionaryDynamics.even_odd_central_binom_bridge
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:50:27.072078+00:00
-- url     : https://prove2.me/submissions/7a739bb6-5f7b-4148-960a-ad65a6c403ae

import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES
import Theorems.hex_eb.hex_ad.Thm_NonCommutativeEvolutionaryDynamics_binom_symm

open NonCommutativeEvolutionaryDynamics

theorem solution (m : Nat) (hm : 1 ≤ m) :
    binom (2 * m) m = 2 * binom (2 * m - 1) (m - 1) := by
  cases m with
  | zero => omega
  | succ k =>
      have h2m : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      have hsub1 : (2 * k + 1) + 1 - 1 = 2 * k + 1 := by omega
      have hsub2 : (k + 1) - 1 = k := by omega
      rw [h2m, hsub1, hsub2]
      have hstep : binom ((2 * k + 1) + 1) (k + 1) = binom (2 * k + 1) k + binom (2 * k + 1) (k + 1) := rfl
      rw [hstep]
      have hsym := binom_symm (2 * k + 1) k (by omega)
      have hsub3 : 2 * k + 1 - k = k + 1 := by omega
      rw [hsub3] at hsym
      omega
