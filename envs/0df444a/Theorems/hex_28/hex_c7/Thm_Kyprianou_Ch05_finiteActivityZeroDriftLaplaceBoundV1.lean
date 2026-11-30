-- Prove2me | Theorems.hex_28.hex_c7.Thm_Kyprianou_Ch05_finiteActivityZeroDriftLaplaceBoundV1
-- name    : Kyprianou.Ch05.finiteActivityZeroDriftLaplaceBoundV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:15:01.329809+00:00
-- url     : https://prove2.me/theorems/28c72b80-4a0c-4f4a-a448-93e6d775f19f
-- title:
--   Finite-activity zero-drift Laplace exponent is bounded by jump intensity
-- statement:
--   The finite positive-jump measure makes the Lévy integrand integrable, and for a nonnegative Laplace parameter the integrand is between zero and one on its support. Integrating the bound gives the jump intensity as an upper bound on the zero-drift Laplace exponent.
-- source:
--   Kyprianou (2006), Exercise 5.5(iv), finite activity

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem Kyprianou.Ch05.finiteActivityZeroDriftLaplaceBoundV1
    (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hTriplet : IsKilledLaplaceTriplet 0 0 Pi Phi)
    (hFinite : Pi (Ioi (0 : ℝ)) ≠ ⊤) (theta : ℝ) (hTheta : 0 ≤ theta) :
    Phi theta ≤ (Pi (Ioi (0 : ℝ))).toReal := by sorry
