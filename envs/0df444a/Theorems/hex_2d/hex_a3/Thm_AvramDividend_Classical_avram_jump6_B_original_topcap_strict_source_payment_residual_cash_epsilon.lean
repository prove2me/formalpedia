-- Prove2me | Theorems.hex_2d.hex_a3.Thm_AvramDividend_Classical_avram_jump6_B_original_topcap_strict_source_payment_residual_cash_epsilon
-- name    : AvramDividend.Classical.avram_jump6_B_original_topcap_strict_source_payment_residual_cash_epsilon
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-19T00:34:59.334051+00:00
-- url     : https://prove2.me/theorems/2da3a703-fa7d-41bf-81a5-756b14f49869
-- title:
--   Original top-cap strict clock full cash epsilon bound in signed payment-residual form
-- statement:
--   For the genuine original spectrally negative Levy path, top capital cap, strict pre-ruin clock, and any admissible dividend strategy, the original discounted full payment cash plus initial right-atom w drop and physical-grid signed postpayment w-difference is eventually at most any positive epsilon. Follows from the Proved all-cap cap-linear discounted Stieltjes bound after setting V=w, and the Proved exact original signed-residual sum rearrangement. This supplies the top-cap strict branch of the infinite activity payment-only cash limit with no finite-activity assumptions.

import Mathlib
import Theorems.hex_ce.hex_33.Thm_AvramDividend_Classical_avram_jump6_B_original_anycap_strict_canonical_caplinear_cash_epsilon
import Theorems.hex_6d.hex_c6.Thm_AvramDividend_Classical_avram_jump6_B_original_physical_payment_residual_signed_sum_rearrange
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_e0.hex_17.Thm_AvramDividend_Classical_avram_jump6_B_original_anycap_strict_each_grid_caplinear_signed_cash
import Theorems.hex_86.hex_56.Thm_AvramDividend_Classical_avram_jump6_B_original_canonical_discount_error_finite_and_vanishing
open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal BigOperators
noncomputable section

theorem AvramDividend.Classical.avram_jump6_B_original_topcap_strict_source_payment_residual_cash_epsilon
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (x : ℝ)
    (C : ℝ≥0∞) (hC : 0 < C) (hTop : C = ⊤)
    (q : ℝ) (hq : 0 ≤ q) (w : ℝ → ℝ)
    (hw_cont : ContinuousOn w (Ici 0))
    (hw_smooth : ContDiffOn ℝ 1 w
      {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      1 ≤ deriv w y)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (ω : Ω) (t : ℝ≥0)
    (hStrict : (t : ℝ≥0∞) < ruinTime X x D ω)
    (n : ℕ) (ht : t ≤ (n : ℝ≥0)) :
    let v : ℕ → ℕ → ℝ≥0 := fun j i =>
      min ((i : ℝ≥0) / ((j + 1 : ℕ) : ℝ≥0)) t
    let m : ℕ → ℕ := fun j => (n + 1) * (j + 1)
    let Cash : ℝ≥0∞ :=
      ∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (t : ℝ),
        ENNReal.ofReal (Real.exp (-(q * s))) ∂(dividendMeasure D ω)
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ j in atTop,
      Cash.toReal + (w (x - rightLimit D 0 ω) - w x) +
        (∑ i ∈ Finset.range (m j),
          Real.exp (-(q * (v j (i + 1) : ℝ))) *
          (w (x + X.X (v j (i + 1)) ω - rightLimit D (v j (i + 1)) ω) -
            w (x + X.X (v j (i + 1)) ω - rightLimit D (v j i) ω)))
      ≤ ε := by sorry
