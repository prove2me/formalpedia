-- Prove2me | solution 1 for KilledVonMisesBridge.weighted_turan_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:05:53.083696+00:00
-- url     : https://prove2.me/submissions/7d3fac69-b243-4f93-a0e5-1b0ed7382bc0

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S
import Theorems.hex_28.hex_ac.Thm_KilledVonMisesBridge_rat_add_pos
import Theorems.hex_06.hex_13.Thm_KilledVonMisesBridge_rat_mul_pos
import Theorems.hex_22.hex_f9.Thm_KilledVonMisesBridge_weighted_turan_factorization

open KilledVonMisesBridge

theorem solution (m u v c : Rat)
    (hm : 1 ≤ m) (hu : 0 < u) (hc : 0 < c)
    (hamos : (2 * m + 1) * c < v - u) :
    0 < deltaExpanded m u v c := by
  rw [weighted_turan_factorization m u v c]
  unfold deltaFactored
  have hP : 0 < (v - u) - (2 * m + 1) * c := by grind
  have hS : 0 < (u + v) - 3 * c := by
    have hnn : 0 ≤ (2 * m + 1) - 3 := by grind
    have hd : 0 ≤ ((2 * m + 1) - 3) * c := Rat.mul_nonneg hnn (Rat.le_of_lt hc)
    grind
  have hprod : 0 < ((u + v) - 3 * c) * ((v - u) - (2 * m + 1) * c) :=
    rat_mul_pos hS hP
  have hc2 : 0 < c * c := rat_mul_pos hc hc
  have h2m1 : 0 < 2 * m + 1 := by grind
  have hthird : 0 < (2 * m + 1) * c * c := by
    have h := rat_mul_pos h2m1 hc2
    grind
  have hinner : 0 < ((u + v) - 3 * c) * ((v - u) - (2 * m + 1) * c) + (2 * m + 1) * c * c :=
    rat_add_pos hprod hthird
  have hpref : 0 < 2 * m * (m + 1) := by
    have h2m0 : 0 < 2 * m := by grind
    have hm1 : 0 < m + 1 := by grind
    exact rat_mul_pos h2m0 hm1
  exact rat_mul_pos hpref hinner
