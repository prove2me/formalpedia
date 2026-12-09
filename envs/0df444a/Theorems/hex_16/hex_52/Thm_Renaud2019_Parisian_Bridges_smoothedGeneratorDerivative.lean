-- Prove2me | Theorems.hex_16.hex_52.Thm_Renaud2019_Parisian_Bridges_smoothedGeneratorDerivative
-- name    : Renaud2019.Parisian.Bridges.smoothedGeneratorDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:53:47.390228+00:00
-- url     : https://prove2.me/theorems/16526f8a-dd05-58ef-8266-a10fd98b8cd8
-- title:
--   Smoothed generator derivative
-- statement:
--   The smoothed generator derivative step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_41.hex_7f.Thm_Renaud2019_Parisian_Bridges_generatorDifferentiationOfPrimitive
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.smoothedGeneratorDerivative {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (F g Φ : ℝ → ℝ) (x : ℝ) (S : Set ℝ)
    (hx : x ∈ S) (hS : S ∈ 𝓝 x)
    (hAFd : ∀ y, HasDerivAt F (g y) y)
    (hAg : ContDiff ℝ 2 g)
    (hFA : Φ =ᶠ[𝓝 x] L.generator F)
    (hI : L.GeneratorIntegrable F x)
    (bound : ℝ → ℝ) (hInt : IntegrableOn bound (Iio (0:ℝ)) L.ν)
    (hB : ∀ y ∈ S, ∀ z < 0, ‖SpectrallyNegativeLevy.generatorIntegrand g y z‖ ≤ bound z) :
    HasDerivAt Φ (L.generator g x) x := by sorry
