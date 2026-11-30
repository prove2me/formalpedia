-- Prove2me | solution 1 for FoundationsML.MultiClass.independent_events_union_exp_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:47:10.388254+00:00
-- url     : https://prove2.me/submissions/73725eb2-18fa-461b-93e1-c61558db9c5e

import Mathlib

open MeasureTheory ProbabilityTheory

theorem solution {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : ι → Set Ω)
    (hAm : ∀ k, MeasurableSet (A k)) (hA : iIndepSet A μ) (K : Finset ι) (a : ι → ℝ)
    (ha : ∀ k ∈ K, a k ≤ μ.real (A k)) :
    1 - Real.exp (-∑ k ∈ K, a k) ≤ μ.real (⋃ k ∈ K, A k) := by
  have hP := hA.isProbabilityMeasure
  -- the intersection of complements
  have hint : μ (⋂ k ∈ K, (A k)ᶜ) = ∏ k ∈ K, μ ((A k)ᶜ) :=
    (iIndepSet_iff A μ).1 hA K (fun k _ =>
      (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _)).compl)
  have hint' : μ.real (⋂ k ∈ K, (A k)ᶜ) = ∏ k ∈ K, (1 - μ.real (A k)) := by
    rw [Measure.real, hint, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← Measure.real, measureReal_compl (hAm k), probReal_univ]
  have hle : ∏ k ∈ K, (1 - μ.real (A k)) ≤ Real.exp (-∑ k ∈ K, a k) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_le_prod
    · intro k _
      have : μ.real (A k) ≤ 1 := by
        have := measureReal_mono (μ := μ) (Set.subset_univ (A k)) (measure_ne_top _ _)
        rwa [probReal_univ] at this
      linarith
    · intro k hk
      have := Real.add_one_le_exp (-a k)
      linarith [ha k hk]
  -- complement of the union
  have hcompl : (⋃ k ∈ K, A k)ᶜ = ⋂ k ∈ K, (A k)ᶜ := by
    ext x; simp
  have hmeas : MeasurableSet (⋃ k ∈ K, A k) :=
    Finset.measurableSet_biUnion K (fun k _ => hAm k)
  have hu : μ.real (⋃ k ∈ K, A k) = 1 - μ.real (⋂ k ∈ K, (A k)ᶜ) := by
    rw [← hcompl, measureReal_compl hmeas, probReal_univ]; ring
  rw [hu, hint']
  linarith
