-- Prove2me | solution 14 for mathlib_riemannHypothesis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T21:26:05.151124+00:00
-- url     : https://prove2.me/submissions/aa8374c1-658d-42ed-b39e-b31b7687f533

import Mathlib
import Theorems.hex_d6.hex_ee.Thm_BroughanRH_landau
import Theorems.hex_b7.hex_d5.Thm_LandauFunction_landau_riemann_hypothesis_iff

theorem solution : RiemannHypothesis :=
  LandauFunction.landau_riemann_hypothesis_iff.mp BroughanRH.landau
