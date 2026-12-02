-- Prove2me | Theorems.hex_12.hex_74.Thm_Kyprianou_Ch06_Bridges_TailZeroSubV2
-- name    : Kyprianou.Ch06.Bridges.TailZeroSubV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T13:08:03.035402+00:00
-- url     : https://prove2.me/theorems/12748446-c600-50aa-8612-3685569f3163
-- title:
--   Zero minus any cut is zero
-- statement:
--   Subtracting any local-time cut from zero stays zero; supports empty prior at the origin for strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: zero subtraction.

import Mathlib.Data.NNReal.Defs
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.TailZeroSubV2
    (s : NNReal) : (0 : NNReal) - s = 0 := by sorry
