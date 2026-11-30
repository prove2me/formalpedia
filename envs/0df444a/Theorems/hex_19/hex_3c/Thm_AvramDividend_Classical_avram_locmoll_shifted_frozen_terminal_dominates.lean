-- Prove2me | Theorems.hex_19.hex_3c.Thm_AvramDividend_Classical_avram_locmoll_shifted_frozen_terminal_dominates
-- name    : AvramDividend.Classical.avram_locmoll_shifted_frozen_terminal_dominates
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:35:52.169942+00:00
-- url     : https://prove2.me/theorems/193ca4d8-ece0-52aa-9a4b-4017fa43e9c9
-- title:
--   The shifted frozen smooth stopped reward dominates the original stopped reward
-- statement:
--   At a stopping clock no later than either ruin, freezing the strategy removes its terminal dividend atom but preserves all earlier cash. The dividend secant condition absorbs the removed atom into the prepayment payoff. A smooth translated majorant at increased initial capital therefore dominates the full original stopped reward pathwise, including zero-time and zero-reserve terminal values.
-- source:
--   Supporting 86a88792-93f3-4f00-b45d-6c5293c328a5; exact atom split 54ad337e-58e2-4faa-80df-f3cd87fc02cc.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_shifted_frozen_terminal_dominates
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (Y : SpectrallyNegativeLevy P 𝓕.rightCont) (hYX : Y.X = X.X)
    (x e q : ℝ) (hq : 0 ≤ q) (w g : ℝ → ℝ)
    (hg : ∀ y : ℝ, w (y-e) ≤ g y)
    (D E : ℝ≥0 → Ω → ℝ)
    (hD : IsAdmissibleLe X x ⊤ D) (hE : IsAdmissibleLe Y (x+e) ⊤ E)
    (τ : Ω → ℝ≥0)
    (hτ : ∀ ω, (τ ω : ℝ≥0∞) ≤ ruinTime X x D ω)
    (hτY : ∀ ω, (τ ω : ℝ≥0∞) ≤ ruinTime Y (x+e) E ω)
    (hEq : ∀ ω t, t ≤ τ ω → E t ω = D t ω)
    (hR : ∀ ω, rightLimit E (τ ω) ω = E (τ ω) ω)
    (hMeasure : ∀ ω, (dividendMeasure E ω).restrict (Ico 0 (τ ω : ℝ)) =
      (dividendMeasure D ω).restrict (Ico 0 (τ ω : ℝ)))
    (hjump : ∀ ω (t : ℝ≥0), (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω - (rightLimit D t ω - D t ω))) :
    ∀ ω, Real.exp (-(q*(τ ω : ℝ))) *
      w (if τ ω = 0 ∨ (τ ω : ℝ≥0∞) < ruinTime X x D ω then
        x+X.X (τ ω) ω-rightLimit D (τ ω) ω
        else riskProcess X x D (τ ω) ω) +
      (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (τ ω : ℝ),
        ENNReal.ofReal (Real.exp (-(q*t))) ∂(dividendMeasure D ω)).toReal ≤
      Real.exp (-(q*(τ ω : ℝ))) *
        g (if τ ω = 0 ∨ (τ ω : ℝ≥0∞) < ruinTime Y (x+e) E ω then
          x+e+Y.X (τ ω) ω-rightLimit E (τ ω) ω
          else riskProcess Y (x+e) E (τ ω) ω) +
      (∫⁻ t in paymentTimes (ruinTime Y (x+e) E ω) ∩ Iic (τ ω : ℝ),
        ENNReal.ofReal (Real.exp (-(q*t))) ∂(dividendMeasure E ω)).toReal := by sorry
