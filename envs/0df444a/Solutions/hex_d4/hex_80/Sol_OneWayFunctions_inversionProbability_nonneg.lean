-- Prove2me | solution 1 for OneWayFunctions.inversionProbability_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T03:02:31.732009+00:00
-- url     : https://prove2.me/submissions/e8f1c62e-c0bc-4349-a670-697334b08b3b

import Mathlib
import Definitions.hex_c4.hex_27.Def_OWF_Defs
open OneWayFunctions
theorem solution (f : List Bool → List Bool)
    (invert : ℕ × List Bool × List Bool → List Bool) (n coins : ℕ) :
    0 ≤ inversionProbability f invert n coins := by
  unfold inversionProbability
  positivity

