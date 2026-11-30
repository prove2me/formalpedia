-- Prove2me | solution 1 for AvramDividend.Classical.avram_wave6_chat05_ubv_positive_core_minimal_429e
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T05:04:57.378759+00:00
-- url     : https://prove2.me/submissions/8dc3d409-2868-48c8-9c14-1b06dbf498f9

import Theorems.hex_5d.hex_fe.Thm_AvramDividend_Classical_avram_wave6_chat05_ubv_strictly_positive_initial_core
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical

theorem _root_.solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw0 : 0 ≤ w 0)
    (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω →
      0 ≤ w (riskProcess X x D t ω))
    (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))
    (T : ℝ) (hT : 0 ≤ T) :
    (∫⁻ ω, ∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic T,
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω) ∂P) ≤
      ENNReal.ofReal (w x)  := by
  first
  | exact @_root_.AvramDividend.Classical.avram_wave6_chat05_ubv_strictly_positive_initial_core
  | (apply @_root_.AvramDividend.Classical.avram_wave6_chat05_ubv_strictly_positive_initial_core <;> assumption)
  | (intros; apply @_root_.AvramDividend.Classical.avram_wave6_chat05_ubv_strictly_positive_initial_core <;> assumption)
  | (intros; exact _root_.AvramDividend.Classical.avram_wave6_chat05_ubv_strictly_positive_initial_core ‹_›)

