-- Prove2me | solution 1 for RefractedLevy2010.Bridges.bvApproximationRawDriftDiverges
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:32:09.687816+00:00
-- url     : https://prove2.me/submissions/86c890d3-ed1a-4533-97d3-3216209b1baf

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

theorem solution (ν : Measure ℝ) (c σ : ℝ) (hσ : 0≤σ)
    (hUBV : ¬(σ=0 ∧ (∫⁻ z in Ioo (-1:ℝ) 0,ENNReal.ofReal |z| ∂ν)<⊤))
    (r : ℕ → ℝ) (hr : ∀ n,0<r n) (hR : Antitone r) (hr0 : Tendsto r atTop (𝓝 0))
    (hFin : ∀ n, IntegrableOn (fun z => -z) (Ioo (-1:ℝ) 0 ∩ Iic (-r n)) ν)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => c + (∫ z in Ioo (-1:ℝ) 0 ∩ Iic (-r n), -z ∂ν) + σ*(m n:ℝ))
      atTop atTop := by
  let A (n : ℕ) := Ioo (-1:ℝ) 0 ∩ Iic (-r n)
  let L (n : ℕ) := ∫⁻ z in A n, ENNReal.ofReal (-z) ∂ν
  let I (n : ℕ) := ∫ z in A n,-z ∂ν
  have hAm (n : ℕ) : MeasurableSet (A n) := measurableSet_Ioo.inter measurableSet_Iic
  have hIn (n : ℕ) : ∀ᵐ z ∂(ν.restrict (A n)), 0 ≤ -z := by
    filter_upwards [ae_restrict_mem (hAm n)] with z hz using neg_nonneg.mpr hz.1.2.le
  have hO (n : ℕ) : ENNReal.ofReal (I n) = L n :=
    ofReal_integral_eq_lintegral_ofReal (hFin n) (hIn n)
  have hI0 (n : ℕ) : 0≤I n := integral_nonneg_of_ae (hIn n)
  by_cases h : 0<σ
  · have H : Tendsto (fun n => c+σ*(m n:ℝ)) atTop atTop := by
      have H₁ : Tendsto (fun n => (m n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
      have H₂ : Tendsto (fun n => σ*(m n:ℝ)) atTop atTop := by
        apply tendsto_atTop.mpr
        intro a
        filter_upwards [(tendsto_atTop.mp H₁) (a/σ)] with n hn
        exact ((div_le_iff₀ h).mp hn).trans_eq (mul_comm _ _)
      exact tendsto_atTop_add_const_left _ c H₂
    exact tendsto_atTop_mono (fun n => by linarith [hI0 n]) H
  have hs : σ=0 := le_antisymm (le_of_not_gt h) hσ
  have hInf : (∫⁻ z in Ioo (-1:ℝ) 0,ENNReal.ofReal |z| ∂ν)=⊤ := by
    by_contra! H
    exact hUBV ⟨hs,lt_top_iff_ne_top.mpr H⟩
  have hAu : (⋃ n,A n)=Ioo (-1:ℝ) 0 := by
    ext z
    constructor
    · rintro hz
      obtain ⟨n,hn⟩ := mem_iUnion.mp hz
      exact hn.1
    · intro hz
      obtain ⟨n,hn⟩ := ((tendsto_order.mp hr0).2 (-z) (neg_pos.mpr hz.2)).exists
      exact mem_iUnion.mpr ⟨n,hz,by exact mem_Iic.mpr (by linarith)⟩
  have hMono : Monotone A := fun n k h z hz =>
    ⟨hz.1,hz.2.trans (neg_le_neg (hR h))⟩
  have hTop : (⨆ n,L n)=⊤ := by
    rw [← setLIntegral_iUnion_of_directed (fun z => ENNReal.ofReal (-z)) hMono.directed_le,hAu,← hInf]
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro z hz
    simp only [abs_of_neg hz.2]
  have hLL : Tendsto L atTop (𝓝 ⊤) := hTop ▸ tendsto_atTop_iSup (fun n k h =>
    lintegral_mono_set (hMono h))
  have hIL : Tendsto I atTop atTop := by
    apply tendsto_atTop.mpr
    intro B
    have H := (tendsto_order.mp hLL).1 (ENNReal.ofReal B) ENNReal.ofReal_lt_top
    filter_upwards [H] with n hn
    by_cases hB : 0≤B
    · rw [← hO n] at hn
      exact (lt_of_not_ge (fun h => hn.not_ge (ENNReal.ofReal_le_ofReal h))).le
    · exact (le_of_not_ge hB).trans (hI0 n)
  simpa only [hs,zero_mul,add_zero,I,A] using tendsto_atTop_add_const_left _ c hIL
