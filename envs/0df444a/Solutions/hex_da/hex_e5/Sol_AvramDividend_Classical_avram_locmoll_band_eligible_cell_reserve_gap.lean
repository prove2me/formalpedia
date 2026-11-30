-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_eligible_cell_reserve_gap
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T10:17:35.248665+00:00
-- url     : https://prove2.me/submissions/7f305e35-00c4-4bfc-8494-7dd10ad81ca6

import Mathlib
import Theorems.hex_e5.hex_1c.Thm_AvramDividend_Classical_avram_locmoll_band_eligible_cell_mass
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (θ l r : ℝ≥0) (hlr : l < r) (hrθ : r ≤ θ)
    (hθ : (θ : ℝ≥0∞) ≤ ruinTime X x D ω) :
    let μ := (dividendMeasure D ω).restrict
      (paymentTimes (ruinTime X x D ω) ∩ Iic (θ : ℝ))
    let z := x + X.X r ω - rightLimit D l ω
    let b := if r = θ ∧ ¬ (r = 0 ∨ (r : ℝ≥0∞) < ruinTime X x D ω)
      then riskProcess X x D r ω else x + X.X r ω - rightLimit D r ω
    b ≤ z ∧ z-b = (μ (Ioc (l : ℝ) (r : ℝ))).toReal := by 
  dsimp only
  have hm := avram_locmoll_band_eligible_cell_mass X x D hD ω l r θ hlr hrθ hθ
  dsimp only at hm
  have hr0 : r ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlr)
  by_cases he : (r : ℝ≥0∞) < ruinTime X x D ω
  · have hb : ¬ (r = θ ∧ ¬ (r = 0 ∨ (r : ℝ≥0∞) < ruinTime X x D ω)) :=
      fun h => h.2 (Or.inr he)
    simp only [if_pos he] at hm
    rw [if_neg hb,hm]
    have h := ENNReal.toReal_nonneg (a := ((dividendMeasure D ω).restrict
      (paymentTimes (ruinTime X x D ω) ∩ Iic (θ : ℝ))) (Ioc (l : ℝ) (r : ℝ)))
    rw [hm] at h
    constructor <;> linarith
  · have hr : r = θ := by
      apply le_antisymm hrθ
      by_contra! hn
      exact he ((show (r : ℝ≥0∞) < (θ : ℝ≥0∞) by exact_mod_cast hn).trans_le hθ)
    have hb : r = θ ∧ ¬ (r = 0 ∨ (r : ℝ≥0∞) < ruinTime X x D ω) :=
      ⟨hr,fun h => h.elim hr0 he⟩
    simp only [if_neg he] at hm
    rw [if_pos hb,hm]
    have h := ENNReal.toReal_nonneg (a := ((dividendMeasure D ω).restrict
      (paymentTimes (ruinTime X x D ω) ∩ Iic (θ : ℝ))) (Ioc (l : ℝ) (r : ℝ)))
    rw [hm] at h
    unfold riskProcess
    constructor <;> linarith
