-- Prove2me | Theorems.hex_26.hex_89.Thm_Kyprianou_Ch05_levyZeroGaussianExponentNormSqV1
-- name    : Kyprianou.Ch05.levyZeroGaussianExponentNormSqV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:04:46.510358+00:00
-- url     : https://prove2.me/theorems/2689c6c2-d0d7-4473-8f4a-1da8961ca81c
-- title:
--   Squared characteristic exponential from a zero-Gaussian Levy triplet
-- statement:
--   Adapt the proved Chapter 4 real-part calculation, without division by frequency; the squared complex exponential norm is the real exponential of twice the real part.
-- source:
--   Kyprianou (2006), Exercise 5.9; characteristic-function Wiener argument.

import Mathlib
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch05.levyZeroGaussianExponentNormSqV1
    (T : LevyKhintchineTriple) (hσ : T.gaussianVariance = 0)
    (t : ℝ≥0) (u : ℝ) :
    ‖Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent T u)‖ ^ 2 =
      Real.exp (-2 * (t : ℝ) * (∫ z, 1 - Real.cos (u * z) ∂T.levyMeasure)) := by sorry
