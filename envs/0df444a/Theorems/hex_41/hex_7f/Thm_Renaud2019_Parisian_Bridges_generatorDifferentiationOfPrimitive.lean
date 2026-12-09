-- Prove2me | Theorems.hex_41.hex_7f.Thm_Renaud2019_Parisian_Bridges_generatorDifferentiationOfPrimitive
-- name    : Renaud2019.Parisian.Bridges.generatorDifferentiationOfPrimitive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:45:29.254889+00:00
-- url     : https://prove2.me/theorems/417f10d4-5a16-5813-9f1f-326b99f908dc
-- title:
--   Generator differentiation of primitive
-- statement:
--   The generator differentiation of primitive step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_10.hex_f6.Thm_AvramDividend_Classical_levyWeight_integrable
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.generatorDifferentiationOfPrimitive {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (F g : ℝ → ℝ) (hF : ∀ x, HasDerivAt F (g x) x)
    (x : ℝ) (S : Set ℝ) (hx : x ∈ S) (hS : S ∈ 𝓝 x)
    (hg : ∀ y ∈ S, DifferentiableAt ℝ g y)
    (hGauss : L.σ ≠ 0 → HasDerivAt (iteratedDeriv 2 F) (iteratedDeriv 2 g x) x)
    (hI : L.GeneratorIntegrable F x) (bound : ℝ → ℝ)
    (hInt : IntegrableOn bound (Iio (0:ℝ)) L.ν)
    (hB : ∀ y ∈ S, ∀ z < 0, ‖SpectrallyNegativeLevy.generatorIntegrand g y z‖ ≤ bound z) :
    HasDerivAt (L.generator F) (L.generator g x) x := by sorry
