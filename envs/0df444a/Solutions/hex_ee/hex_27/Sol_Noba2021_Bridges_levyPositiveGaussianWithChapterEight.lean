-- Prove2me | solution 1 for Noba2021.Bridges.levyPositiveGaussianWithChapterEight
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:39:17.724731+00:00
-- url     : https://prove2.me/submissions/8e8f8509-165b-4175-933d-7eccbd0a9267

import Theorems.hex_84.hex_e1.Thm_Noba2021_Bridges_levyZeroGaussianWithChapterEight
import Theorems.hex_b1.hex_b6.Thm_Noba2021_Bridges_levyPositiveGaussianWithChapterEightFromPure
import Mathlib
open MeasureTheory ProbabilityTheory Kyprianou.Ch01 Complex
open scoped NNReal
set_option autoImplicit false

theorem solution
    (T : ProbabilityTheory.LevyKhintchineTriple)
    (hpositive : 0 < T.gaussianVariance) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∃ (μ : Measure Ω) (X : ℝ≥0 → Ω → ℝ),
        IsProbabilityMeasure μ ∧ IsLevyProcess X μ ∧
        (∀ t, Measurable (X t)) ∧
        ∀ (t : ℝ≥0) (ξ : ℝ),
          charFun (μ.map (X t)) ξ =
            Complex.exp ((((t : ℝ) : ℂ)) * Kyprianou.Ch01.levyTripleExponent T ξ) := by
  exact Noba2021.Bridges.levyPositiveGaussianWithChapterEightFromPure T hpositive
    Noba2021.Bridges.levyZeroGaussianWithChapterEight
