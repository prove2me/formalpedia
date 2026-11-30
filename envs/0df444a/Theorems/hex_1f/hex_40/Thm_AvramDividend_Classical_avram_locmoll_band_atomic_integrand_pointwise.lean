-- Prove2me | Theorems.hex_1f.hex_40.Thm_AvramDividend_Classical_avram_locmoll_band_atomic_integrand_pointwise
-- name    : AvramDividend.Classical.avram_locmoll_band_atomic_integrand_pointwise
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:05:44.507396+00:00
-- url     : https://prove2.me/theorems/1f408b9a-950e-4f27-b6af-788891e7ae47
-- title:
--   Physical zero-extended atom integrand equals the discounted signed right-payment residual
-- statement:
--   Physical zero-extended atom integrand equals the discounted signed right-payment residual
-- source:
--   Exact atomic integral decomposition of 9391a15d-7ae4-4db1-93a0-da5d719d2d4b

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_band_atomic_integrand_pointwise
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (x q : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (H : ℝ≥0)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) :
    let S : Set ℝ := paymentTimes (ruinTime X x D ω) ∩ Iic (H : ℝ)
    let U : Set ℝ := {t : ℝ | rightLimit D t.toNNReal ω = D t.toNNReal ω}
    let μ := (dividendMeasure D ω).restrict S
    let Q : ℝ → ℝ → ℝ := fun a b => if a = b then deriv g a else (g a - g b) / (a - b)
    let F : ℝ → ℝ := fun t => Real.exp (-(q * t)) *
      (1 - Q (riskProcess X x D t.toNNReal ω)
        (x + X.X t.toNNReal ω - rightLimit D t.toNNReal ω))
    (∀ s : ℝ≥0, F (s : ℝ) * (rightLimit D s ω - D s ω) =
      Real.exp (-(q * (s : ℝ))) *
        ((rightLimit D s ω - D s ω) + g (x + X.X s ω - rightLimit D s ω) -
          g (riskProcess X x D s ω))) →
    ∀ s : ℝ≥0, (S ∩ Uᶜ).indicator (fun t : ℝ => μ.real {t} • F t) (s : ℝ) = if s ≤ H ∧ (s = 0 ∨ (s : ℝ≥0∞) < ruinTime X x D ω) then
        Real.exp (-(q * (s : ℝ))) *
          ((rightLimit D s ω - D s ω) + g (x + X.X s ω - rightLimit D s ω) -
            g (riskProcess X x D s ω))
      else 0 := by sorry
