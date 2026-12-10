-- Prove2me | solution 1 for Mata2024.Bridges.disjointEpisodeRewardSum
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:46:01.087862+00:00
-- url     : https://prove2.me/submissions/f4b66f8e-195a-476f-8977-bd9c259f20a6

import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false
open scoped Classical

theorem solution {A : Type} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (H : A→ℝ) (hmH : Measurable H) (C : ℝ)
    (hH : ∀ a,0≤H a ∧ H a≤C) (S : ℕ→Set A) (hmS : ∀ n,MeasurableSet (S n))
    (hD : ∀ᵐ a ∂μ, ∀ i j,a∈S i → a∈S j → i=j)
    (hSum : Summable (fun n => ∫ a,(S n).indicator H a ∂μ)) :
    (∫ a,(⋃ n,S n).indicator H a ∂μ) = ∑' n, ∫ a,(S n).indicator H a ∂μ := by
  let R (n : ℕ) := (S n).indicator H
  have hn (n : ℕ) (a : A) : 0 ≤ R n a := by
    unfold R
    by_cases h : a∈S n
    · rw [indicator_of_mem h]; exact (hH a).1
    · simp [indicator_of_notMem h]
  have hI (n : ℕ) : Integrable (R n) μ := Integrable.of_bound
    (hmH.indicator (hmS n)).aestronglyMeasurable C (ae_of_all _ fun a => by
      rw [Real.norm_of_nonneg (hn n a)]
      rcases em (a∈S n) with h|h
      · simpa only [R,indicator_of_mem h] using (hH a).2
      · change (S n).indicator H a ≤ C
        rw [indicator_of_notMem h]
        exact (hH a).1.trans (hH a).2)
  have he : (⋃ n,S n).indicator H =ᵐ[μ] fun a => ∑' n,R n a := by
    filter_upwards [hD] with a ha
    by_cases h : a∈⋃ n,S n
    · obtain ⟨n,hn⟩ := mem_iUnion.mp h
      rw [indicator_of_mem h,tsum_eq_single n]
      · exact (indicator_of_mem hn H).symm
      · intro j hj
        exact indicator_of_notMem (fun hj' => hj (ha j n hj' hn)) H
    · rw [indicator_of_notMem h]
      have hb (n : ℕ) : R n a=0 :=
        indicator_of_notMem (fun hn => h (mem_iUnion.mpr ⟨n,hn⟩)) H
      simp only [hb,tsum_zero]
  have hS' : Summable (fun n => ∫ a,‖R n a‖ ∂μ) := by
    simpa only [Real.norm_of_nonneg (hn _ _)] using hSum
  rw [integral_congr_ae he]
  exact (integral_tsum_of_summable_integral_norm hI hS').symm
