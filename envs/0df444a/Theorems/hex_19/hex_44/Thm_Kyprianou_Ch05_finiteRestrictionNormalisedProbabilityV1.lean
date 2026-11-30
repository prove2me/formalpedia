-- Prove2me | Theorems.hex_19.hex_44.Thm_Kyprianou_Ch05_finiteRestrictionNormalisedProbabilityV1
-- name    : Kyprianou.Ch05.finiteRestrictionNormalisedProbabilityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:07:02.569902+00:00
-- url     : https://prove2.me/theorems/19441f72-6a38-419d-9195-f807284b4aa4
-- title:
--   Normalised finite nonzero restriction is a probability measure
-- statement:
--   Normalising a finite nonzero restricted measure gives mass one.
-- source:
--   Kyprianou (2006), Exercise 5.9; Jensen reduction.

import Mathlib
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.finiteRestrictionNormalisedProbabilityV1
    (ν : Measure ℝ) (s : Set ℝ)
    (h0 : ν s ≠ 0) (ht : ν s ≠ ⊤) :
    IsProbabilityMeasure ((ν s)⁻¹ • ν.restrict s) := by sorry
