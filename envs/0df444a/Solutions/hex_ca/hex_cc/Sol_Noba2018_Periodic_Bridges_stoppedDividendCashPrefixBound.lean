-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.stoppedDividendCashPrefixBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:20:18.121902+00:00
-- url     : https://prove2.me/submissions/5735da3f-83b9-4aeb-8ecb-dc12a405e5cf

import Theorems.hex_56.hex_47.Thm_AvramDividend_Classical_dividendMeasure_Ico_zero_eq_dividendValue
import Theorems.hex_4f.hex_22.Thm_AvramDividend_Classical_dividendMeasure_singleton_eq_rightLimit_sub

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (hx : 0 ≤ x) (hc : 0 ≤ L.c) (w : Ω)
    (hpath : ∀ t : ℝ≥0, L.X t w = L.c * (t : ℝ))
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissible L x D)
    (hPrefix : ∀ μ : Measure ℝ, ∀ b C : ℝ,
      (∀ s : ℝ, 0 ≤ s → s < b → μ (Icc 0 s) ≤ ENNReal.ofReal C) →
      μ (Ico 0 b) ≤ ENNReal.ofReal C) :
    ∀ t > 0, ((dividendMeasure D w).restrict (paymentTimes (ruinTime L x D w))) (Iio t)
      ≤ ENNReal.ofReal (x+L.c*t) := by
  intro t ht
  let σ := ruinTime L x D w
  rw [Measure.restrict_apply measurableSet_Iio]
  change dividendMeasure D w (Iio t ∩ paymentTimes σ) ≤ _
  by_cases hσ : σ = 0
  · have he : paymentTimes σ = {0} := by
      rw [hσ]
      ext u
      simp [paymentTimes]
      rintro rfl
      exact le_rfl
    have hAtom : dividendMeasure D w ({0} : Set ℝ) =
        ENNReal.ofReal (rightLimit D 0 w - D 0 w) := by
      simpa only [NNReal.coe_zero] using dividendMeasure_singleton_eq_rightLimit_sub D hD.1 w 0
    rw [he]
    calc
      _ ≤ dividendMeasure D w ({0} : Set ℝ) := measure_mono inter_subset_right
      _ ≤ ENNReal.ofReal x := by
        have h := hD.2 w 0 (Or.inl rfl)
        rw [riskProcess, L.X_zero, add_zero, hD.1.1, sub_zero] at h
        rw [hAtom]
        exact ENNReal.ofReal_le_ofReal (by simpa [hD.1.1] using h)
      _ ≤ _ := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (mul_nonneg hc ht.le))
  · let m := min (ENNReal.ofReal t) σ
    have hm : m ≠ ⊤ := ne_of_lt ((min_le_left _ _).trans_lt ENNReal.ofReal_lt_top)
    have hmσ : m ≤ σ := min_le_right _ _
    have hmt : m.toReal ≤ t := (ENNReal.le_ofReal_iff_toReal_le hm ht.le).mp (min_le_left _ _)
    have he : Iio t ∩ paymentTimes σ = Ico 0 m.toReal := by
      ext y
      simp only [mem_inter_iff, mem_Iio, paymentTimes, mem_setOf_eq, mem_Ico]
      constructor
      · rintro ⟨hyt,hy₀,hyσ⟩
        refine ⟨hy₀,(ENNReal.ofReal_lt_iff_lt_toReal hy₀ hm).mp ?_⟩
        have h₁ : ENNReal.ofReal y < ENNReal.ofReal t :=
          (ENNReal.ofReal_lt_ofReal_iff ht).mpr hyt
        have h₂ : ENNReal.ofReal y < σ := by
          rcases hyσ with rfl | hh
          · simpa using (bot_lt_iff_ne_bot.mpr hσ)
          · exact hh
        exact lt_min h₁ h₂
      · rintro ⟨hy₀, hy⟩
        have hh := (ENNReal.ofReal_lt_iff_lt_toReal hy₀ hm).mpr hy
        exact ⟨hy.trans_le hmt,hy₀,Or.inr (hh.trans_le hmσ)⟩
    rw [he]
    refine (hPrefix (dividendMeasure D w) m.toReal (x+L.c*m.toReal) ?_).trans
      (ENNReal.ofReal_le_ofReal (add_le_add_right (mul_le_mul_of_nonneg_left hmt hc) x))
    intro s hs hs'
    let u : ℝ := (s+m.toReal)/2
    have hu₀ : 0 ≤ u := by dsimp [u]; linarith
    have hus : s < u := by dsimp [u]; linarith
    have hum : u < m.toReal := by dsimp [u]; linarith
    have htime : ((u.toNNReal : ℝ≥0) : ℝ≥0∞) < σ := by
      change ENNReal.ofReal u < σ
      exact ((ENNReal.ofReal_lt_iff_lt_toReal hu₀ hm).mpr hum).trans_le hmσ
    have hR : 0 ≤ riskProcess L x D u.toNNReal w := by
      by_contra! h
      have hh : σ ≤ ((u.toNNReal : ℝ≥0) : ℝ≥0∞) := by
        unfold σ ruinTime
        exact iInf_le_of_le u.toNNReal (iInf_le _ h)
      exact (not_lt_of_ge hh) htime
    have hU : D u.toNNReal w ≤ x+L.c*u := by
      unfold riskProcess at hR
      rw [hpath, Real.coe_toNNReal _ hu₀] at hR
      linarith
    calc
      _ ≤ dividendMeasure D w (Ico (0 : ℝ) (u.toNNReal : ℝ)) := by
        apply measure_mono
        intro z hz
        exact ⟨hz.1, by rw [Real.coe_toNNReal _ hu₀]; exact hz.2.trans_lt hus⟩
      _ = ENNReal.ofReal (D u.toNNReal w) :=
        dividendMeasure_Ico_zero_eq_dividendValue D hD.1 w u.toNNReal
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        (hU.trans (add_le_add_right (mul_le_mul_of_nonneg_left hum.le hc) x))
