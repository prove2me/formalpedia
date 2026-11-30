-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.countableObservationPositiveSections
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T05:09:44.502154+00:00
-- url     : https://prove2.me/submissions/b3f90df3-4b80-4114-aab9-14e8e5fac159

import Theorems.hex_a6.hex_ce.Thm_Kyprianou_Ch06_WorkerC_countableEssentialEventCover
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

/-- Countably many deterministic observations from a full-measure set
detect every positive section in a countable family of windows. -/
theorem solution {T Omega : Type} [MeasurableSpace T] [MeasurableSpace Omega]
    (mu : Measure T) [SFinite mu] (P : Measure Omega) [IsProbabilityMeasure P]
    (C : Set (T × Omega)) (hC : MeasurableSet C)
    (G : Set T) (hG : ∀ᵐ t ∂mu, t ∈ G)
    (J : Nat → Set T) (hJ : ∀ n, MeasurableSet (J n)) :
    ∃ D : Set T, D.Countable ∧ D ⊆ G ∧
      ∀ᵐ w ∂P, ∀ n, 0 < mu ({t | (t,w) ∈ C} ∩ J n) →
        ∃ t ∈ D, t ∈ J n ∧ (t,w) ∈ C := by
  classical
  let A (t : T) := {w | (t,w) ∈ C}
  have hA (t : T) : MeasurableSet (A t) :=
    hC.preimage (measurable_const.prodMk measurable_id)
  have hcover (n : Nat) := Kyprianou.Ch06.WorkerC.countableEssentialEventCover
    P A (G ∩ J n) (fun i _ => hA i)
  choose d hd hdG hnull using hcover
  let D := ⋃ n : Nat, d n
  refine ⟨D,Set.countable_iUnion hd, iUnion_subset (fun n => (hdG n).trans inter_subset_left),?_⟩
  have he (n : Nat) : ∀ᵐ w ∂P, 0 < mu ({t | (t,w) ∈ C} ∩ J n) →
      ∃ t ∈ D, t ∈ J n ∧ (t,w) ∈ C := by
    letI : Countable (d n) := (hd n).to_subtype
    let U := ⋃ i : d n, A i.val
    have hU : MeasurableSet U := MeasurableSet.iUnion (fun i : d n => hA i.val)
    let B : Set (T × Omega) := C ∩ (Prod.fst ⁻¹' J n) ∩ (Prod.snd ⁻¹' Uᶜ)
    have hB : MeasurableSet B := (hC.inter (measurable_fst (hJ n))).inter (measurable_snd hU.compl)
    have hzero : ∀ᵐ t ∂mu, ∀ᵐ w ∂P, (t,w) ∉ B := by
      filter_upwards [hG] with t ht
      by_cases hj : t ∈ J n
      · have h : ∀ᵐ w ∂P, w ∉ A t \ U := ae_iff.mpr (by
          simp only [not_not]
          change P (A t \ U) = 0
          exact hnull n t ⟨ht,hj⟩)
        filter_upwards [h] with w hw
        intro hb
        exact hw (show w ∈ A t \ U from ⟨hb.1.1,hb.2⟩)
      · exact Eventually.of_forall fun w hw => hj hw.1.2
    have hflip : ∀ᵐ w ∂P, ∀ᵐ t ∂mu, (t,w) ∉ B :=
      (Measure.ae_ae_comm hB.compl).mp hzero
    filter_upwards [hflip] with w hw
    intro hp
    have hwU : w ∈ U := by
      by_contra hn
      have hzero' : mu ({t | (t,w) ∈ C} ∩ J n) = 0 := by
        apply measure_mono_null _ (ae_iff.mp hw)
        intro t ht hnot
        exact hnot ⟨⟨ht.1,ht.2⟩,hn⟩
      exact (ne_of_gt hp) hzero'
    obtain ⟨i,hi⟩ := mem_iUnion.mp hwU
    exact ⟨i.val,mem_iUnion.mpr ⟨n,i.property⟩,(hdG n i.property).2,hi⟩
  exact ae_all_iff.mpr he
