-- Prove2me | solution 21 for AvramDividend.Classical.local_verification
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-05T12:03:37.681669+00:00
-- url     : https://prove2.me/submissions/81c62841-bfd3-4f22-965b-b614096dbc71

import Mathlib.Probability.Process.Filtration
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_6b.hex_88.Thm_AvramDividend_Classical_avram_limit1_capped_value_eq_iSup_natural_ruin_stopped
import Theorems.hex_cb.hex_5d.Thm_AvramDividend_Classical_admissible_cap_dividendValue_le_bounded_variation
import Theorems.hex_61.hex_bb.Thm_AvramDividend_Classical_admissible_cap_nat_horizon_bound_unbounded_variation
import Theorems.hex_77.hex_17.Thm_AvramDividend_Classical_avram_sweep16_original_natural_ruin_stopped_cash_le_dividendValue
import Theorems.hex_61.hex_c1.Thm_AvramDividend_Classical_valueFunctionLe_top_eq_valueFunction

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw_cont : ContinuousOn w (Ici 0)) (hw0 : 0 ≤ w 0) (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth :
      (¬ X.BoundedVariation → ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C}) ∧
      (X.BoundedVariation → ContDiffOn ℝ 1 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C}))
    (hw_hjb : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ max (X.generator w y - q * w y) (1 - deriv w y) = 0) :
    (∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x ≤ C → valueFunctionLe X q C x ≤ ENNReal.ofReal (w x)) ∧
      (C = ⊤ → ∀ x : ℝ, 0 ≤ x → valueFunction X q x ≤ ENNReal.ofReal (w x)) := by
  have hcap : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x ≤ C →
      valueFunctionLe X q C x ≤ ENNReal.ofReal (w x) := by
    intro x hx hxC
    rw [avram_limit1_capped_value_eq_iSup_natural_ruin_stopped X q C x]
    apply iSup_le
    intro D
    apply iSup_le
    intro hD
    apply iSup_le
    intro n
    rcases em X.BoundedVariation with hBV | hUBV
    · have hperpetual :=
        admissible_cap_dividendValue_le_bounded_variation
          X hX hBV q hq w C hC hw_cont hw0 hw_neg
          (hw_smooth.2 hBV) hw_hjb x hx hxC D hD
      exact (avram_sweep16_original_natural_ruin_stopped_cash_le_dividendValue
        X q x D n).trans hperpetual
    · exact admissible_cap_nat_horizon_bound_unbounded_variation
        X hX hUBV q hq w C hC hw_cont hw0 hw_neg
        (hw_smooth.1 hUBV) hw_hjb x hx hxC D hD n
  refine ⟨hcap, ?_⟩
  intro htop x hx
  have hxC : ENNReal.ofReal x ≤ C := by
    simp [htop]
  have h := hcap x hx hxC
  simpa only [htop, valueFunctionLe_top_eq_valueFunction] using h
