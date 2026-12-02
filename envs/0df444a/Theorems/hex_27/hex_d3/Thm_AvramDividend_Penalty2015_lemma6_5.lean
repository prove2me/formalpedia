-- Prove2me | Theorems.hex_27.hex_d3.Thm_AvramDividend_Penalty2015_lemma6_5
-- name    : AvramDividend.Penalty2015.lemma6_5
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T07:21:44.312367+00:00
-- url     : https://prove2.me/theorems/27d3933c-7f34-5b32-b256-fae4908b7762
-- title:
--   Lemma 6.5 (Band generator convolution and Laplace criterion)
-- statement:
--   The derivative-weighted gain difference for an optimal reflecting band equals the scale Stieltjes convolution of the generator residual and is strictly negative. For a band the nonpositivity of its generator residual is equivalent to complete monotonicity of its negative Laplace transform. Band gains are eventually nonincreasing. The derivative-weighted convolution is stated for the zero-cost case, where Appendix C gives the formula explicitly.
--
--   The printed derivative-weighted identity (6.8) fails for positive fees. Under left smooth fit the corrected integrated convolution uses the scale increment W(b+c)-W(l). The zero-fee formula is retained.
--
--   For bounded variation, the continuous boundary value fixes the shifted harmonic extension; for unbounded variation the integrated identity uses left smooth fit.
-- source:
--   Avram, Palmowski and Pistorius (2015), doi:10.1214/14-AAP1038, Lemma 6.5.

import Definitions.hex_0d.hex_e3.Def_AvramDividend_Penalty2015_BandOptimisation
open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace AvramDividend.Penalty2015
open _root_.AvramDividend.Classical

theorem lemma6_5 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w) :
    let F := gerberFunction L q W w
    (∀ l b : ℝ, IsLastBand K 0 W F l b → K = 0 → 0 < b →
      let v := bandProfile K W F w l b
      ∀ c > 0, (derivWithin W (Ici (b + c)) (b + c)) *
        (bandGain K W F l (b + c) - bandGain K W F l b) =
        (∫ y in Ico (0 : ℝ) c, bandResidual L q b v (c - y) ∂stieltjesMeasure W) ∧
        (∫ y in Ico (0 : ℝ) c, bandResidual L q b v (c - y) ∂stieltjesMeasure W) < 0) ∧
    (∀ l b : ℝ, IsLastBand K 0 W F l b → 0 < K →
      let v := bandProfile K W F w l b
      (L.BoundedVariation ∨ HasDerivWithinAt v 1 (Iic b) b) →
      ∀ c > 0,
        (W (b + c) - W l) *
          (bandGain K W F l (b + c) - bandGain K W F l b) =
          (∫ y in Ioo (0 : ℝ) c, W (c - y) * bandResidual L q b v y) ∧
        (∫ y in Ioo (0 : ℝ) c, W (c - y) * bandResidual L q b v y) < 0) ∧
    (∀ l b : ℝ, BandLevels K 0 l b → 0 < b →
      let v := bandProfile K W F w l b
      ((∀ y > 0, bandResidual L q b v y ≤ 0) ↔
        CompletelyMonotoneAbove (phi L q) (residualTransform L q b v))) ∧
    (∀ l ≥ 0, ∃ c > l, AntitoneOn (bandGain K W F l) (Ici c)) := by
  sorry

end AvramDividend.Penalty2015
