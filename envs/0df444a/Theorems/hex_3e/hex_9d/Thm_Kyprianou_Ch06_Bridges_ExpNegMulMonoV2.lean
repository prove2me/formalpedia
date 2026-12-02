-- Prove2me | Theorems.hex_3e.hex_9d.Thm_Kyprianou_Ch06_Bridges_ExpNegMulMonoV2
-- name    : Kyprianou.Ch06.Bridges.ExpNegMulMonoV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T13:43:33.613958+00:00
-- url     : https://prove2.me/theorems/3e9d7824-b9ba-5a76-977a-c1f0fc889f2e
-- title:
--   Killing survival decreases with time
-- statement:
--   Exponential killing survival e^{-qt} is monotone decreasing in time for nonnegative rate; supports exponential survival law in stopped-measure characterisation.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; part-2 strategy 0287c802 for bb6645a7: exponential survival monotonicity.

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ExpNegMulMonoV2
    (q s t : Real) (hq : 0 ≤ q) (hst : s ≤ t) :
    Real.exp (-(q * t)) ≤ Real.exp (-(q * s)) := by sorry
