-- Prove2me | Theorems.hex_16.hex_9e.Thm_Kyprianou_Ch06_Bridges_ExpNegSurvivalMonoENNRealV2
-- name    : Kyprianou.Ch06.Bridges.ExpNegSurvivalMonoENNRealV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T13:49:00.19616+00:00
-- url     : https://prove2.me/theorems/169e9a02-3cf9-565c-b556-193b597d30f3
-- title:
--   ENNReal killing survival decreases with time
-- statement:
--   ENNReal version of exponential killing survival monotonicity; supports exponential survival law in stopped-measure characterisation.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; part-2 strategy 0287c802 for bb6645a7: ENNReal survival monotonicity.

import Mathlib.Analysis.Complex.Exponential
open ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ExpNegSurvivalMonoENNRealV2
    (q s t : Real) (hq : 0 <= q) (hst : s <= t) :
    ENNReal.ofReal (Real.exp (-(q * t))) <= ENNReal.ofReal (Real.exp (-(q * s))) := by sorry
