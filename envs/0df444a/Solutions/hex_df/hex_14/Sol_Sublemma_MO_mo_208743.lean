-- Prove2me | solution 1 for Sublemma.MO.mo_208743
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:33:09.611153+00:00
-- url     : https://prove2.me/submissions/159a589d-342c-489e-ac97-89b89e5f8b90

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

set_option autoImplicit false
open MeasureTheory Set

theorem solution : (∫ x in Ioi (0:ℝ), Real.exp (-(x^2))) = Real.sqrt Real.pi / 2 := by
  have h := integral_gaussian_Ioi 1
  simpa [neg_one_mul, div_one] using h
