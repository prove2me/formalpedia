-- Prove2me | solution 2 for ModPHammingCapacity.odd_cancel_two_mod
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:19:38.372772+00:00
-- url     : https://prove2.me/submissions/df62e5b7-b780-4b2e-89df-09a61eb00153

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem solution (p : Nat) (hp_odd : p % 2 = 1) (s : Int)
    (hanti : (s + s) % (p : Int) = 0) : s % (p : Int) = 0 := by
  have hp_pos : (0 : Int) < (p : Int) := by omega
  have h0 : 0 ≤ s % (p : Int) := Int.emod_nonneg s (by omega)
  have hlt : s % (p : Int) < (p : Int) := Int.emod_lt_of_pos s hp_pos
  have h2 : (2 * (s % (p : Int))) % (p : Int) = 0 := by
    have : 2 * (s % (p : Int)) = s % (p : Int) + s % (p : Int) := by omega
    rw [this, ← Int.add_emod, hanti]
  have hq : 2 * (s % (p : Int)) = (p : Int) * ((2 * (s % (p : Int))) / (p : Int)) := by
    have := Int.emod_add_mul_ediv (2 * (s % (p : Int))) (p : Int)
    omega
  by_cases hr0 : s % (p : Int) = 0
  · exact hr0
  · have h2r_pos : 0 < 2 * (s % (p : Int)) := by omega
    have h2r_lt : 2 * (s % (p : Int)) < 2 * (p : Int) := by omega
    have hdiv1 : (2 * (s % (p : Int))) / (p : Int) = 1 := by
      have hge1 : 1 ≤ (2 * (s % (p : Int))) / (p : Int) := by
        by_cases hle0 : (2 * (s % (p : Int))) / (p : Int) ≤ 0
        · have : (p : Int) * ((2 * (s % (p : Int))) / (p : Int)) ≤ 0 :=
            Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle0
          omega
        · omega
      have hlt2 : (2 * (s % (p : Int))) / (p : Int) < 2 := by
        by_cases hge2 : 2 ≤ (2 * (s % (p : Int))) / (p : Int)
        · have : (p : Int) * 2 ≤ (p : Int) * ((2 * (s % (p : Int))) / (p : Int)) :=
            Int.mul_le_mul_of_nonneg_left hge2 (by omega)
          omega
        · omega
      omega
    rw [hdiv1, Int.mul_one] at hq
    have hp_even : (p : Int) % 2 = 0 := by omega
    have hp_odd_int : (p : Int) % 2 = 1 := by exact_mod_cast hp_odd
    omega
