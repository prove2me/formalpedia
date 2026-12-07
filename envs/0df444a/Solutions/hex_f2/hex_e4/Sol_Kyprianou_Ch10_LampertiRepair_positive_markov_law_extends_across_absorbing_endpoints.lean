-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.positive_markov_law_extends_across_absorbing_endpoints
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:48:52.266915+00:00
-- url     : https://prove2.me/submissions/72f3311b-a309-433f-bcb9-49a1a4f38e30

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y Z : Ω → ℝ≥0∞) (hY : Measurable Y) (hZ : Measurable Z)
    (A : Set Ω) (B : Set ℝ≥0∞) (hB : MeasurableSet B) (K : ℝ≥0∞ → ℝ≥0∞)
    (hAbs : ∀ᵐ w ∂P, (Y w = 0 → Z w = 0) ∧ (Y w = ⊤ → Z w = ⊤))
    (hK0 : K 0 = B.indicator (fun _ => 1) 0)
    (hKtop : K ⊤ = B.indicator (fun _ => 1) ⊤)
    (hPos :
      P ((A ∩ {w | Y w ∈ Ioo (0 : ℝ≥0∞) ⊤}) ∩ Z ⁻¹' B) =
        ∫⁻ w in A ∩ {w | Y w ∈ Ioo (0 : ℝ≥0∞) ⊤}, K (Y w) ∂P) :
    P (A ∩ Z ⁻¹' B) = ∫⁻ w in A, K (Y w) ∂P := by
  let C := {w | Y w ∈ Ioo (0 : ℝ≥0∞) ⊤}
  let T := Z ⁻¹' B
  let f := T.indicator (fun _ => (1 : ℝ≥0∞))
  have hC : MeasurableSet C := hY measurableSet_Ioo
  have hT : MeasurableSet T := hZ hB
  have hI (S : Set Ω) : P (S ∩ T) = ∫⁻ w in S, f w ∂P := by
    change P (S ∩ T) = ∫⁻ w, T.indicator (fun _ => (1 : ℝ≥0∞)) w ∂P.restrict S
    rw [lintegral_indicator_fun_one hT,Measure.restrict_apply hT,inter_comm]
  have hIPos : (∫⁻ w in A ∩ C, f w ∂P) = ∫⁻ w in A ∩ C, K (Y w) ∂P :=
    (hI (A ∩ C)).symm.trans hPos
  have hIRest : (∫⁻ w in A \ C, f w ∂P) = ∫⁻ w in A \ C, K (Y w) ∂P := by
    apply lintegral_congr_ae
    have hh : ∀ᵐ w ∂P.restrict (A \ C), (Y w = 0 → Z w = 0) ∧ (Y w = ⊤ → Z w = ⊤) :=
      hAbs.filter_mono ae_restrict_le
    have hNC : ∀ᵐ w ∂P.restrict (A \ C), w ∉ C := by
      exact ae_restrict_of_ae_restrict_of_subset (sdiff_subset_compl A C)
        (ae_restrict_mem hC.compl)
    filter_upwards [hh,hNC] with w hw hn
    have hEnd : Y w = 0 ∨ Y w = ⊤ := by
      by_cases h0 : Y w = 0
      · exact Or.inl h0
      · right
        by_contra ht
        exact hn ⟨pos_iff_ne_zero.mpr h0,lt_top_iff_ne_top.mpr ht⟩
    have hF : f w = B.indicator (fun _ => 1) (Z w) := by
      by_cases hb : Z w ∈ B <;> simp [f,T,hb]
    rw [hF]
    rcases hEnd with h0|ht
    · rw [hw.1 h0,h0,hK0]
    · rw [hw.2 ht,ht,hKtop]
  change P (A ∩ T) = ∫⁻ w in A, K (Y w) ∂P
  rw [hI A,← Measure.restrict_inter_add_sdiff A hC,
    lintegral_add_measure,lintegral_add_measure,hIPos,hIRest]
