-- Prove2me | solution 1 for SU2Migdal.master_crossing_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:17:45.285222+00:00
-- url     : https://prove2.me/submissions/59e45cf0-2db6-4ce2-a8fc-743b7585bb08

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN
import Theorems.hex_ed.hex_a0.Thm_SU2Migdal_chebU_ode_eval

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem solution (n : Nat) (X Y w : Int) :
    let Un   := pEval (chebU n) w
    let Un'  := pEval (pDeriv (chebU n)) w
    let Un'' := pEval (pDeriv (pDeriv (chebU n))) w
    let fierz8 := 4 * (w - X * Y) * Un' + (2 * X * X + 2 * Y * Y + 4 * w * w - 4 * X * Y * w - 4) * Un''
    let fk8    := -4 * casimir4 n * Un + 4 * (4 * w - X * Y) * Un'
                  + 2 * (X * X + Y * Y + 4 * w * w - 2 * X * Y * w - 4) * Un''
    fierz8 = fk8 := by
  have hode := chebU_ode_eval n w
  grind
