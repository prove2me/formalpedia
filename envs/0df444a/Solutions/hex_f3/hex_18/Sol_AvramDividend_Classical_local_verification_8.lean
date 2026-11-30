-- Prove2me | solution 8 for AvramDividend.Classical.local_verification
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-30T10:37:39.383842+00:00
-- url     : https://prove2.me/submissions/31dcb458-9b38-4a11-ace5-d1f2e5197291

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_6c.hex_39.Thm_AvramDividend_Classical_admissible_cap_truncated_dividendValue_le
import Theorems.hex_33.hex_51.Thm_AvramDividend_Classical_local_verification_from_uniform_truncated_hjb_budget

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
  -- The finite-horizon inequality already carries the source cap, reserve,
  -- nonnegative-boundary, and smoothness hypotheses.
  apply local_verification_from_uniform_truncated_hjb_budget X q w C
  intro x hx hxC D hD n
  exact admissible_cap_truncated_dividendValue_le
    X hX q hq w C hC hw_cont hw0 hw_neg hw_smooth hw_hjb
    x hx hxC D hD (n : ℝ) (by exact_mod_cast (Nat.zero_le n))
