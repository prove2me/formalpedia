-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.measurable_disjoint_start_fibres
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T12:18:30.208974+00:00
-- url     : https://prove2.me/submissions/ad148595-66e1-4818-a1b1-63925d5b5b2b

import Mathlib.MeasureTheory.MeasurableSpace.Embedding

open MeasureTheory Set Function
set_option autoImplicit false

theorem solution {ι D V : Type*} [MeasurableSpace D] [MeasurableSpace V]
    (F : ι → D → V) :
    (∀ i, MeasurableEmbedding (@Sigma.mk ι (fun _ => D) i)) ∧
    ((∀ i, Measurable (F i)) → Measurable (fun z : Sigma (fun _ : ι => D) => F z.1 z.2)) := by
  constructor
  · intro i
    let j (v : D) : Sigma (fun _ : ι => D) := ⟨i,v⟩
    have hj : Injective j := by intro a b h; exact congrArg (fun w : Sigma (fun _ : ι => D) => w.2) h
    have hM : Measurable j := measurable_iff_le_map.mpr (iInf_le _ i)
    refine ⟨hj,hM,?_⟩
    intro U hU
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro k
    change MeasurableSet ((@Sigma.mk ι (fun _ => D) k) ⁻¹' (j '' U))
    by_cases hk : k = i
    · subst k
      change MeasurableSet (j ⁻¹' (j '' U))
      rw [Set.preimage_image_eq _ hj]
      exact hU
    · have hEmpty : (@Sigma.mk ι (fun _ => D) k) ⁻¹' (j '' U) = ∅ := by
        ext u
        exact ⟨fun ⟨v,_,he⟩ => (hk (congrArg Sigma.fst he).symm).elim,False.elim⟩
      rw [hEmpty]
      exact MeasurableSet.empty
  · intro h U hU
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro i
    exact h i hU
