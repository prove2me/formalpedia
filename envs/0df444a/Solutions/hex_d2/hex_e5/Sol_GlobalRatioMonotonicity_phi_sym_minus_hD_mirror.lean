-- Prove2me | solution 1 for GlobalRatioMonotonicity.phi_sym_minus_hD_mirror
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T19:26:57.560453+00:00
-- url     : https://prove2.me/submissions/a0336189-d655-46c7-9097-2f82757e20ab

import Mathlib.Tactic.Ring
import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution (Pp Qp : Rat) :
    phiSym (1 - Pp) (1 - Qp) - (19 / 20 : Rat) * dPoly (1 - Pp) (1 - Qp) =
      39 / 10 - (79 / 10 : Rat) * (Pp + Qp) + 4 * (Pp * Pp + Qp * Qp + Pp * Qp) := by
  unfold phiSym dPoly; ring
