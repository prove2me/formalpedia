-- Prove2me | Theorems.hex_0e.hex_d0.Thm_Kyprianou_Ch05_exponentialCosineJensenV1
-- name    : Kyprianou.Ch05.exponentialCosineJensenV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:04:27.899074+00:00
-- url     : https://prove2.me/theorems/0ed0c1de-d10b-4750-a88e-2c196ed4f0bf
-- title:
--   Jensen inequality for the cosine-deficit exponential
-- statement:
--   Jensen's inequality for the convex exponential applied to the bounded nonpositive random variable -a(1-cos(uz)).
-- source:
--   Kyprianou (2006), Exercise 5.9; characteristic-function Wiener argument.

import Mathlib
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch05.exponentialCosineJensenV1
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℝ) (ha : 0 ≤ a) (u : ℝ) :
    Real.exp (-a * (∫ z, 1 - Real.cos (u * z) ∂μ)) ≤
      ∫ z, Real.exp (-a * (1 - Real.cos (u * z))) ∂μ := by sorry
