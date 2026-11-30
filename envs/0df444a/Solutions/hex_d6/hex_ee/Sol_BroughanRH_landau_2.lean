-- Prove2me | solution 2 for BroughanRH.landau
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T21:26:15.526217+00:00
-- url     : https://prove2.me/submissions/59d27eaf-4ac5-4252-a804-bfafbeff74bb

import Mathlib
import Theorems.hex_f1.hex_ec.Thm_mathlib_riemannHypothesis
import Theorems.hex_26.hex_1c.Thm_LandauFunction_landau_of_riemannHypothesis

theorem solution :
    ∀ᶠ n : ℕ in Filter.atTop, Real.log (LandauFunction.landau n) < Real.sqrt (LandauFunction.logIntegralInv n) :=
  LandauFunction.landau_of_riemannHypothesis mathlib_riemannHypothesis
