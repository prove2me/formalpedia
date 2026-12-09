-- Prove2me | solution 1 for BesselWronskianParity.small_beta_anchor_coeff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:58:44.683866+00:00
-- url     : https://prove2.me/submissions/09ab423c-774f-4ec7-9175-010aab842f06

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem solution :
    (-4096 : Int) * (-4) = 4 * (256 * 16) := by
  decide
