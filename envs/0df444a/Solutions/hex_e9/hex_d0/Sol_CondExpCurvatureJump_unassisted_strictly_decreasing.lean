-- Prove2me | solution 1 for CondExpCurvatureJump.unassisted_strictly_decreasing
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:29:15.295854+00:00
-- url     : https://prove2.me/submissions/bd47b162-b537-4678-978b-9b42695f8abc

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem solution (d1 d2 : Int) (_hd1 : 2 ≤ d1) (hlt : d1 < d2) :
    -(d2 - 2) * (2 * d1) < -(d1 - 2) * (2 * d2) := by
  have h1 : -(d1 - 2) * (2 * d2) - (-(d2 - 2) * (2 * d1)) = 4 * (d2 - d1) := by grind
  omega
