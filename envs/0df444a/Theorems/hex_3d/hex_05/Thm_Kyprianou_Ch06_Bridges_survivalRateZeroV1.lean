-- Prove2me | Theorems.hex_3d.hex_05.Thm_Kyprianou_Ch06_Bridges_survivalRateZeroV1
-- name    : Kyprianou.Ch06.Bridges.survivalRateZeroV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T14:19:55.175327+00:00
-- url     : https://prove2.me/theorems/3d059dd3-9886-536e-b0d4-2abbd2a5f5ac
-- title:
--   Tiny: zero rate survival is one
-- statement:
--   Zero killing rate gives unit survival for Theorem 6.15 q=0 branch.
-- source:
--   Kyprianou (2006), Theorem 6.15 q=0 unkilled branch; tiny helper isolating exp(-0*s)=1 for stoppedRegenerativeExcursionMeasureCharacterisationV2.

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.SetSemiring
set_option autoImplicit false
open Real MeasureTheory
open scoped ENNReal

namespace Kyprianou.Ch06.Bridges

theorem survivalRateZeroV1
    (s : Real) : Real.exp (-(0 : Real) * s) = 1 := by
  sorry

end Kyprianou.Ch06.Bridges
