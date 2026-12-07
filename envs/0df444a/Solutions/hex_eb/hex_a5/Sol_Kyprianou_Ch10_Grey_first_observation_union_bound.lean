-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.first_observation_union_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T10:59:14.453496+00:00
-- url     : https://prove2.me/submissions/a998e9a6-572b-4c70-8667-3ac217a3b829

import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Data.Finset.Max

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

theorem solution {Ω ι : Type*} [m : MeasurableSpace Ω]
    [LinearOrder ι] [Countable ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (past : ι → MeasurableSpace Ω) (hp : Monotone past) (hm : ∀ i, past i ≤ m)
    (A : ι → Set Ω) (D : Set Ω) (hA : ∀ i, @MeasurableSet Ω (past i) (A i))
    (hD : MeasurableSet D) (K : ℝ≥0∞)
    (h : ∀ i (B : Set Ω), @MeasurableSet Ω (past i) B → B ⊆ A i →
      μ (B ∩ D) ≤ K * μ B) :
    μ ((⋃ i, A i) ∩ D) ≤ K := by
  classical
  let E (F : Finset ι) := ⋃ i ∈ F, A i
  have hfinite (F : Finset ι) : μ (E F ∩ D) ≤ K * μ (E F) := by
    induction F using Finset.induction_on_max with
    | empty => simp [E]
    | insert j F hj ih =>
      let B := A j \ E F
      have hOld : @MeasurableSet Ω (past j) (E F) :=
        MeasurableSet.biUnion F.countable_toSet (fun i hi => hp (hj i hi).le _ (hA i))
      have hB := @MeasurableSet.diff Ω (past j) _ _ (hA j) hOld
      have hBm := hm j B hB
      have hDj : μ (B ∩ D) ≤ K * μ B := h j B hB sdiff_subset
      have hUnion : E (insert j F) = E F ∪ B := by
        have hfun : E (insert j F) = A j ∪ E F := by
          ext w
          simp only [E, Finset.mem_insert, mem_iUnion, mem_union]
          aesop
        rw [hfun]
        ext w
        simp only [B,mem_union,Set.mem_sdiff]
        tauto
      have hDisj : Disjoint (E F) B := disjoint_sdiff_right
      rw [hUnion, union_inter_distrib_right,
        measure_union (hDisj.mono inter_subset_left inter_subset_left) (hBm.inter hD),
        measure_union hDisj hBm, mul_add]
      exact add_le_add ih hDj
  have hcover : (⋃ i, A i) ∩ D = ⋃ F : Finset ι, E F ∩ D := by
    ext w
    simp only [E, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨⟨i,hi⟩,hw⟩
      exact ⟨{i},⟨⟨i, by simp,hi⟩,hw⟩⟩
    · rintro ⟨F,⟨⟨i,_,hi⟩,hw⟩⟩
      exact ⟨⟨i,hi⟩,hw⟩
  have hmono : Monotone (fun F : Finset ι => E F ∩ D) := by
    intro F G hFG w hw
    obtain ⟨i,hi⟩ := mem_iUnion.mp hw.1
    obtain ⟨hF,hAi⟩ := mem_iUnion.mp hi
    exact ⟨mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hFG hF,hAi⟩⟩,hw.2⟩
  rw [hcover,hmono.measure_iUnion]
  refine iSup_le fun F => (hfinite F).trans ?_
  calc K * μ (E F) ≤ K * 1 := mul_le_mul' le_rfl (by simpa using measure_mono (μ := μ) (subset_univ (E F)))
       _ = K := mul_one K
