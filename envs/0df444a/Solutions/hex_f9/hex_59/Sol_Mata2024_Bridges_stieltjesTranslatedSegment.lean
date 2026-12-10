-- Prove2me | solution 1 for Mata2024.Bridges.stieltjesTranslatedSegment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:39:38.040653+00:00
-- url     : https://prove2.me/submissions/6784bbf0-e225-473b-928a-40df12d290f9

import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (A : StieltjesFunction ℝ) (hA : ∀ t < 0, A t = 0)
    (τ σ : ℝ) (hτσ : τ < σ) :
    let μ := (A.measure.restrict (Iio (σ-τ))).map (fun t => τ+t)
    μ ((Ico τ σ)ᶜ) = 0 ∧
      ∀ t : ℝ, μ (Iic t) = if t < σ then ENNReal.ofReal (A (t-τ))
          else ENNReal.ofReal (leftLim A (σ-τ)) := by
  dsimp only
  let μ := (A.measure.restrict (Iio (σ-τ))).map (fun t => τ+t)
  have htend : Tendsto A atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
    exact (hA x hx).symm
  have hL : leftLim A 0 = 0 := by
    apply leftLim_eq_of_tendsto
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(self_mem_nhdsWithin : ∀ᶠ u in 𝓝[<] (0:ℝ), u ∈ Iio (0:ℝ))] with x hx
    exact (hA x hx).symm
  have hn : A.measure (Iio 0) = 0 := by
    rw [A.measure_Iio htend,hL,sub_zero,ENNReal.ofReal_zero]
  have hm : Measurable (fun t : ℝ => τ+t) := measurable_const.add measurable_id
  constructor
  · rw [Measure.map_apply hm measurableSet_Ico.compl,
      Measure.restrict_apply (measurableSet_Ico.compl.preimage hm)]
    apply measure_mono_null _ hn
    rintro u ⟨h,hlt⟩
    change τ+u ∉ Ico τ σ at h
    change u < σ-τ at hlt
    by_contra hU
    change ¬ u < 0 at hU
    exact h ⟨by linarith [le_of_not_gt hU],by linarith⟩
  · intro t
    rw [Measure.map_apply hm measurableSet_Iic,Measure.restrict_apply (measurableSet_Iic.preimage hm)]
    have he : (fun u : ℝ => τ+u) ⁻¹' Iic t = Iic (t-τ) := by
      ext u
      simp only [mem_preimage,mem_Iic]
      constructor <;> intro H <;> linarith
    rw [he]
    split_ifs with h
    · have hSub : Iic (t-τ) ⊆ Iio (σ-τ) := by
        intro u hu
        exact (show u ≤ t-τ from hu).trans_lt (sub_lt_sub_right h _)
      rw [inter_eq_left.mpr hSub,A.measure_Iic htend,sub_zero]
    · have hSub : Iio (σ-τ) ⊆ Iic (t-τ) := by
        intro u hu
        exact (show u < σ-τ from hu).le.trans (sub_le_sub_right (le_of_not_gt h) _)
      rw [inter_eq_right.mpr hSub,A.measure_Iio htend,sub_zero]
