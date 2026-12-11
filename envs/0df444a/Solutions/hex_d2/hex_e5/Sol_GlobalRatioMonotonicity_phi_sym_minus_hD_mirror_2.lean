-- Prove2me | solution 2 for GlobalRatioMonotonicity.phi_sym_minus_hD_mirror
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:36:13.078195+00:00
-- url     : https://prove2.me/submissions/b7b00847-0469-408b-ba74-59d15a1660a0

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution (Pp Qp : Rat) :
    phiSym (1 - Pp) (1 - Qp) - (19 / 20 : Rat) * dPoly (1 - Pp) (1 - Qp) =
      39 / 10 - (79 / 10 : Rat) * (Pp + Qp) + 4 * (Pp * Pp + Qp * Qp + Pp * Qp) := by
  unfold phiSym dPoly
  grind
