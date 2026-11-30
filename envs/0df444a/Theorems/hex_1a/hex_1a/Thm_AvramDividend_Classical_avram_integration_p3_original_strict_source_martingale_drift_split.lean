-- Prove2me | Theorems.hex_1a.hex_1a.Thm_AvramDividend_Classical_avram_integration_p3_original_strict_source_martingale_drift_split
-- name    : AvramDividend.Classical.avram_integration_p3_original_strict_source_martingale_drift_split
-- status  : Open
-- author  : @WillR
-- created : 2026-11-04T09:13:59.582037+00:00
-- url     : https://prove2.me/theorems/1a1a0301-29ec-407e-acdd-e9b35f7e0edf
-- title:
--   Original strict-horizon stopped BV pathwise budget with separate L1 centered jump martingale and nonpositive HJB drift
-- statement:
--   Construct on the original stopped BV process a genuine integrable centered jump-martingale remainder M, an integrable nonpositive-in-expectation drift/HJB remainder B, and the literal strict-horizon controlled Stieltjes cash plus surviving terminal pathwise inequality. Their sum yields the previous P3 public residual witness via the already Proved P3-B combination lemma. Do not import the public residual witness or canonical prebudget to prove this stronger construction.
-- source:
--   Source exact independent original-process stochastic construction: derive M from the compensated true-clock jump martingale and B from predictable discounted HJB generator residual, using original BV drift decomposition and pathwise Stieltjes mesh-to-horizon identity. Must not assume canonical prebudget nor the weaker public residual witness.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal

theorem AvramDividend.Classical.avram_integration_p3_original_strict_source_martingale_drift_split
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw_cont : ContinuousOn w (Ici 0)) (hw0 : 0 ≤ w 0)
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 1 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω →
      0 ≤ w (riskProcess X x D t ω))
    (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))
    (T : ℝ) (hT : 0 ≤ T) (hTpos : 0 < T) :
    ∃ M B : Ω → ℝ,
      (Integrable M P ∧ (∫ ω, M ω ∂P) = 0) ∧
      (Integrable B P ∧ (∫ ω, B ω ∂P) ≤ 0) ∧
      (∀ᵐ ω ∂P,
        let S : ℝ≥0 := ⟨T, hT⟩
        (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iio T,
          ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal +
          (if (S : ℝ≥0∞) < ruinTime X x D ω then
            Real.exp (-(q * T)) * w (riskProcess X x D S ω)
          else 0) ≤ w x + M ω + B ω) := by sorry
