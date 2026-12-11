-- Prove2me | solution 1 for NonAbelianADERicciChasms.quad_form_schur_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:50:18.815601+00:00
-- url     : https://prove2.me/submissions/650da2f0-81ee-426c-95d0-485e65efe3b1

import Definitions.hex_f9.hex_0d.Def_NonAbelianADERicciChasms_9H3T5C

open NonAbelianADERicciChasms

theorem solution (A B C p1 p2 : Int) :
    A * (A * (p1 * p1) + 2 * B * (p1 * p2) + C * (p2 * p2))
    = (A * p1 + B * p2) * (A * p1 + B * p2) + (A * C - B * B) * (p2 * p2) := by
  grind
