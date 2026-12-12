-- Prove2me | solution 1 for Airr_8QKBGF.SchurGramHouseholderPEnergy.thm2_householder_cauchy_schwarz_p2
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:57:55.64651+00:00
-- url     : https://prove2.me/submissions/47e03272-5abf-478b-a704-4b9f28296e99

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem solution (tau S2 D : Int) :
    4 * (D - tau) * (tau + S2) ≤ (D + S2) * (D + S2) := by
  have hid : (D + S2) * (D + S2) - 4 * (D - tau) * (tau + S2) =
      (D - 2 * tau - S2)^2 := by grind
  have hs := Int.sq_nonneg (D - 2 * tau - S2)
  omega
