-- Prove2me | solution 1 for jointLawTransfersThroughCountableObservableSectionChoiceV9
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T22:39:12.974925+00:00
-- url     : https://prove2.me/submissions/595c96ed-0b56-4476-bd08-144b4055fbad

import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set Filter Function
set_option autoImplicit false

lemma aux_glue {Ω Z V I : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace V]
    [Countable I] (P : Measure Ω) (X : Ω → Z) (hX : Measurable X)
    (A : I → Ω → V) (hA : ∀ i, Measurable (A i))
    (r : Z → I) (hr : ∀ i, MeasurableSet {z | r z = i}) (S : I → Set Z)
    (hPos : ∀ᵐ w ∂P, X w ∈ S (r (X w))) :
    Measurable (fun w => (X w, A (r (X w)) w)) ∧ ∀ T : Set (Z × V), MeasurableSet T →
      Measure.map (fun w => (X w, A (r (X w)) w)) P T =
        ∑' i, (Measure.map (fun w => (X w, A i w)) (P.restrict (X ⁻¹' S i)))
          (T ∩ ({z | r z = i} ×ˢ (univ : Set V))) := by
  have hg : ∀ i, Measurable (fun w => (X w, A i w)) := fun i => hX.prodMk (hA i)
  have hpre : ∀ T : Set (Z × V), (fun w => (X w, A (r (X w)) w)) ⁻¹' T =
      ⋃ i, (X ⁻¹' {z | r z = i}) ∩ (fun w => (X w, A i w)) ⁻¹' T := by
    intro T; ext w; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_setOf_eq]
    constructor
    · intro h; exact ⟨r (X w), rfl, h⟩
    · rintro ⟨i, hi, h⟩; rw [hi]; exact h
  have hf : Measurable (fun w => (X w, A (r (X w)) w)) := by
    intro T hT
    rw [hpre T]
    exact MeasurableSet.iUnion fun i => (hX (hr i)).inter (hg i hT)
  refine ⟨hf, fun T hT => ?_⟩
  rw [Measure.map_apply hf hT, hpre T]
  have hdisj : Pairwise (Disjoint on fun i => (X ⁻¹' {z | r z = i}) ∩ (fun w => (X w, A i w)) ⁻¹' T) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun w h1 h2 => hij ?_
    have a := h1.1; have b := h2.1
    simp only [mem_preimage, mem_setOf_eq] at a b
    rw [← a, ← b]
  rw [measure_iUnion hdisj (fun i => (hX (hr i)).inter (hg i hT))]
  congr 1; ext i
  have hmeas : MeasurableSet (T ∩ ({z | r z = i} ×ˢ (univ : Set V))) :=
    hT.inter ((hr i).prod MeasurableSet.univ)
  rw [Measure.map_apply (hg i) hmeas]
  have heq : (fun w => (X w, A i w)) ⁻¹' (T ∩ ({z | r z = i} ×ˢ (univ : Set V))) =
      (X ⁻¹' {z | r z = i}) ∩ (fun w => (X w, A i w)) ⁻¹' T := by
    ext w; simp only [mem_preimage, mem_inter_iff, mem_prod, mem_univ, and_true, mem_setOf_eq]
    tauto
  rw [heq]
  have hE : MeasurableSet ((X ⁻¹' {z | r z = i}) ∩ (fun w => (X w, A i w)) ⁻¹' T) :=
    (hX (hr i)).inter (hg i hT)
  rw [Measure.restrict_apply (hE)]
  apply le_antisymm
  · exact measure_mono_ae (hPos.mono fun w hw hwE => by
      refine ⟨hwE, ?_⟩
      have h1 : r (X w) = i := hwE.1
      simpa [h1] using hw) 
  · exact measure_mono inter_subset_left

theorem solution
    {Ω Ω' Z V I : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace Z] [MeasurableSpace V] [Countable I]
    (P : Measure Ω) (Q : Measure Ω')
    (X : Ω → Z) (Y : Ω' → Z) (hX : Measurable X) (hY : Measurable Y)
    (A : I → Ω → V) (B : I → Ω' → V) (hA : ∀ i, Measurable (A i))
    (hB : ∀ i, Measurable (B i))
    (r : Z → I) (hr : ∀ i, MeasurableSet {z | r z = i})
    (S : I → Set Z)
    (hPosP : ∀ᵐ w ∂P, X w ∈ S (r (X w)))
    (hPosQ : ∀ᵐ w ∂Q, Y w ∈ S (r (Y w)))
    (hLaw : ∀ i, Measure.map (fun w => (X w,A i w)) (P.restrict (X ⁻¹' S i)) =
      Measure.map (fun w => (Y w,B i w)) (Q.restrict (Y ⁻¹' S i))) :
    Measure.map (fun w => (X w,A (r (X w)) w)) P =
      Measure.map (fun w => (Y w,B (r (Y w)) w)) Q := by
  obtain ⟨_, h1⟩ := aux_glue P X hX A hA r hr S hPosP
  obtain ⟨_, h2⟩ := aux_glue Q Y hY B hB r hr S hPosQ
  ext T hT
  rw [h1 T hT, h2 T hT]
  simp_rw [hLaw]
