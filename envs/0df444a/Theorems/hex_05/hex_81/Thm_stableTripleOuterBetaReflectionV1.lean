-- Prove2me | Theorems.hex_05.hex_81.Thm_stableTripleOuterBetaReflectionV1
-- name    : stableTripleOuterBetaReflectionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T21:45:18.972699+00:00
-- url     : https://prove2.me/theorems/05816f9f-1923-5adc-8cb6-c4fd3f8e15a0
-- title:
--   Outer beta integral in the stable first-passage triple law
-- statement:
--   For 0<a<1, the unit-barrier integral of (1-y)^(a-1)y^(-a) on [0,1] equals π/sin(πa). Convert the nonnegative integral to Euler’s beta integral and apply the Gamma reflection identity.
-- source:
--   Doney and Kyprianou (2006), Example 7; Euler Beta/Gamma reflection.

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem stableTripleOuterBetaReflectionV1 (a : ℝ) (h0 : 0 < a) (h1 : a < 1) :
    (∫⁻ y : ℝ in Icc 0 1, ENNReal.ofReal ((1-y)^(a-1)*y^(-a)) ∂volume) =
      ENNReal.ofReal (Real.pi / Real.sin (Real.pi*a)) := by sorry
