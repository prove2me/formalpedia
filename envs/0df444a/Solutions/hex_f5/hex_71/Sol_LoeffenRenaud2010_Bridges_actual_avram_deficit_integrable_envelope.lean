-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_avram_deficit_integrable_envelope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T09:53:37.497586+00:00
-- url     : https://prove2.me/submissions/2fb5b646-b52d-418c-a495-9618fa6d3c37

import Theorems.hex_94.hex_58.Thm_LoeffenRenaud2010_Bridges_actual_avram_discounted_deficit_envelope
import Theorems.hex_91.hex_ee.Thm_LoeffenRenaud2010_Bridges_actual_avram_original_discounted_jump_envelope
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (q : ℝ) (hq : 0 < q)
    (hmean : LoeffenRenaud2010.finiteMean X.ν) :
    ∃ E : Ω → ℝ, Integrable E P ∧ ∀ᵐ w ∂P, 0 ≤ E w ∧
      ∀ (x : ℝ) (D : ℝ≥0 → Ω → ℝ),
      LoeffenRenaud2010.admissible X x D →
      (ruinTime X x D w ≠ ⊤ → LoeffenRenaud2010.terminalSurplus X x D w ≤ 0) →
      (ruinTime X x D w = 0 → LoeffenRenaud2010.terminalSurplus X x D w = 0) →
      ‖LoeffenRenaud2010.discountedTerminal X q x 0 1 D w‖ ≤
        (if ruinTime X x D w = ⊤ then 0 else
          Real.exp (-(q/2) * (ruinTime X x D w).toReal)) * E w ∧
      ‖LoeffenRenaud2010.discountedTerminal X q x 0 1 D w‖ ≤ E w := by
  letI : IsProbabilityMeasure P := X.isProbability
  obtain ⟨B,hBm,hBi,hB⟩ :=
    LoeffenRenaud2010.Bridges.actual_avram_original_discounted_jump_envelope X hmean (q/2) (by linarith)
  let E (w : Ω) : ℝ := 1 + (B w).toReal
  have hEn (w : Ω) : 0 ≤ E w := add_nonneg zero_le_one ENNReal.toReal_nonneg
  have hEi : Integrable E P :=
    (integrable_const 1).add (integrable_toReal_of_lintegral_ne_top hBm.aemeasurable hBi.ne)
  refine ⟨E,hEi,?_⟩
  filter_upwards [ae_lt_top hBm hBi.ne] with w hw
  refine ⟨hEn w,?_⟩
  intro x D hD hn hz
  have H := LoeffenRenaud2010.Bridges.actual_avram_discounted_deficit_envelope
    X x (q/2) (by linarith) D hD w (B w) (hB w) hw.ne hn hz
  rw [show 2*(q/2) = q by ring] at H
  refine ⟨H, H.trans ?_⟩
  rw [← one_mul (E w)]
  apply mul_le_mul_of_nonneg_right _ (hEn w)
  split_ifs
  · exact zero_le_one
  · apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) ENNReal.toReal_nonneg
