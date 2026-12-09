-- Prove2me | Theorems.hex_0d.hex_f6.Thm_Renaud2019_Parisian_Bridges_averageGeneratorDerivativeOfDomain
-- name    : Renaud2019.Parisian.Bridges.averageGeneratorDerivativeOfDomain
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T04:01:09.710279+00:00
-- url     : https://prove2.me/theorems/0df630e4-5aae-56c5-b4d9-d27dc94c862d
-- title:
--   Average generator derivative of domain
-- statement:
--   The average generator derivative of domain step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_62.hex_2f.Thm_Renaud2019_Parisian_Bridges_generatorCommutesPositiveShiftAverage
import Theorems.hex_7b.hex_02.Thm_Renaud2019_Parisian_Bridges_primitiveDerivativeUnderShiftAverage
import Theorems.hex_16.hex_52.Thm_Renaud2019_Parisian_Bridges_smoothedGeneratorDerivative
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.averageGeneratorDerivativeOfDomain {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (F g ρ : ℝ → ℝ) (ε x : ℝ) (S : Set ℝ)
    (hx : x ∈ S) (hS : S ∈ 𝓝 x)
    (hρ : Measurable ρ) (hρI : IntegrableOn ρ (Ioo 0 ε))
    (hF : ∀ y, HasDerivAt F (g y) y) (hg : Measurable g)
    (MF : ℝ≥0) (hLF : LipschitzWith MF F)
    (hFi : ∀ y, IntegrableOn (fun t => ρ t*F (y+t)) (Ioo 0 ε))
    (hgi : ∀ y, IntegrableOn (fun t => ρ t*g (y+t)) (Ioo 0 ε))
    (hGauss : L.σ ≠ 0 → ∃ M : ℝ≥0, LipschitzWith M g ∧ ∀ y ≠ 0, DifferentiableAt ℝ g y)
    (hσi : ∀ y ∈ S, IntegrableOn (fun t => ρ t*(L.σ^2/2*iteratedDeriv 2 F (y+t))) (Ioo 0 ε))
    (hJ : ∀ y ∈ S, Integrable
      (fun z : ℝ × ℝ => ρ z.2*SpectrallyNegativeLevy.generatorIntegrand F (y+z.2) z.1)
      ((L.ν.restrict (Iio (0:ℝ))).prod ((volume : Measure ℝ).restrict (Ioo 0 ε))))
    (hν : SFinite (L.ν.restrict (Iio (0:ℝ)))) :
    let A (f : ℝ → ℝ) (y : ℝ) := ∫ t in Ioo 0 ε, ρ t*f (y+t)
    ContDiff ℝ 2 (A g) →
    L.GeneratorIntegrable (A F) x →
    (∃ w, IntegrableOn w (Iio (0:ℝ)) L.ν ∧
      ∀ y ∈ S, ∀ z < 0, ‖SpectrallyNegativeLevy.generatorIntegrand (A g) y z‖ ≤ w z) →
    HasDerivAt (A (L.generator F)) (L.generator (A g) x) x := by sorry
