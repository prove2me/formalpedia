-- Prove2me | solution 1 for Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm3_householder_slope_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:04:48.468052+00:00
-- url     : https://prove2.me/submissions/87cb5a5b-b19c-48ac-b833-5b9f8c69604d

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem solution (k p : Int) :
    p * (k - 2) - 2 * (k - 1) * (p - 1) = (2 * k - 2) - k * p := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_one]
  have h1 : p * k = k * p := Int.mul_comm _ _
  have h2 : 2 * k * p = 2 * (k * p) := Int.mul_assoc _ _ _
  omega
