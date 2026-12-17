-- Prove2me | solution 1 for Sublemma.MSE.mse_3626640
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T03:08:06.296997+00:00
-- url     : https://prove2.me/submissions/12ffa7ca-0c56-4461-ab3d-520453209f5e

import Mathlib
import Definitions.hex_9e.hex_5a.Def_Sublemma_Rem_mse_3626640

set_option autoImplicit false

open Problem

open Problem

theorem solution :
    IsSolution 33 1549034 15613 8 2 3 ∧
    IsSolution 1414 2213459 65 3 2 7 ∧
    IsSolution 9262 15312283 113 3 2 7 ∧
    IsSolution 17 76271 21063928 7 3 2 ∧
    IsSolution 43 96222 30042907 8 3 2 := by
  unfold IsSolution
  decide +kernel
