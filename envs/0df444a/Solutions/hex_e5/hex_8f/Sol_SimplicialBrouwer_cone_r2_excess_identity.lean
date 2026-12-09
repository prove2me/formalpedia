-- Prove2me | solution 1 for SimplicialBrouwer.cone_r2_excess_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:43:30.089933+00:00
-- url     : https://prove2.me/submissions/97087cf1-7365-4a6c-ae6d-67a95e66d728

import Definitions.hex_15.hex_22.Def_SimplicialBrouwerCore_8BWBY5
import Theorems.hex_16.hex_f7.Thm_SimplicialBrouwer_suspension_cone_excess_identity

open SimplicialBrouwer

theorem solution (k : Int) :
    4 * (k * (k + 2)) - 3 * (k * (k + 1)) = k * k + 5 * k := by
  have h := suspension_cone_excess_identity 2 k
  omega
