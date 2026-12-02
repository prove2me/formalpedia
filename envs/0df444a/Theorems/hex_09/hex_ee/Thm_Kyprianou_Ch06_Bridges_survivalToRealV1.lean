-- Prove2me | Theorems.hex_09.hex_ee.Thm_Kyprianou_Ch06_Bridges_survivalToRealV1
-- name    : Kyprianou.Ch06.Bridges.survivalToRealV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T14:19:57.87985+00:00
-- url     : https://prove2.me/theorems/09ee3247-7129-5051-ab5f-cf7ad72a75a8
-- title:
--   Tiny: survival toReal roundtrip
-- statement:
--   toReal roundtrip for Theorem 6.15 survival term, needed for n Einf toReal reasoning.
-- source:
--   Kyprianou (2006), Theorem 6.15 hSurv toReal; tiny helper for stoppedRegenerativeExcursionMeasureCharacterisationV2 survival rate identification.

import Mathlib
set_option autoImplicit false
open Real MeasureTheory
open scoped ENNReal

namespace Kyprianou.Ch06.Bridges

theorem survivalToRealV1
    (q s : Real) : (ENNReal.ofReal (Real.exp (-q * s))).toReal = Real.exp (-q * s) := by
  sorry

end Kyprianou.Ch06.Bridges
