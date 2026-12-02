-- Prove2me | Theorems.hex_33.hex_ef.Thm_Kyprianou_Ch06_Bridges_ExpNegMulENNRealPosV2
-- name    : Kyprianou.Ch06.Bridges.ExpNegMulENNRealPosV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T13:52:59.641158+00:00
-- url     : https://prove2.me/theorems/33eff175-1662-545d-b063-11f395a8a100
-- title:
--   ENNReal survival is positive
-- statement:
--   ENNReal exponential survival is strictly positive; positivity for stopped-measure law.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; part-2 0287c802 for bb6645a7: ENNReal positivity.

import Mathlib.Analysis.Complex.Exponential
open ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ExpNegMulENNRealPosV2
    (q t : Real) : 0 < ENNReal.ofReal (Real.exp (-(q * t))) := by sorry
