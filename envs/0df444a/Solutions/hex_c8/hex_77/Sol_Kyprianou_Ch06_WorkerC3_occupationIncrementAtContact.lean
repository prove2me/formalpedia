-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC3.occupationIncrementAtContact
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:23:47.381425+00:00
-- url     : https://prove2.me/submissions/d504ec7e-b111-456b-a2dc-b167d5f3f857

import Theorems.hex_c5.hex_9e.Thm_Kyprianou_Ch06_WorkerC3_physicalMeasureTranslate
import Theorems.hex_02.hex_41.Thm_Kyprianou_Ch06_WorkerC1_maximumRestartAtContact
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch06
set_option autoImplicit false

/-- Chronological occupation increments are restarted occupation at a maximum contact. -/
theorem solution {Omega : Type} (X : NNReal → Omega → Real) (w : Omega)
    (g : NNReal → NNReal) (s r : NNReal)
    (hs : X s w = runningMaximum X s w)
    (hb : ∀ t, BddAbove ((fun u => X u w) '' Icc 0 t))
    (hC : MeasurableSet (MaximumContactTimes X w))
    (hg : Monotone g)
    (hOcc : ∀ t, (g t : ENNReal) =
      (Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real))))
        (MaximumContactTimes X w ∩ Icc 0 t)) :
    let Y : NNReal → Omega → Real := fun t v => X (s+t) v-X s v
    ((g (s+r)-g s : NNReal) : ENNReal) =
      (Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real))))
        (MaximumContactTimes Y w ∩ Icc 0 r) := by
  dsimp only
  let mu := Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real)))
  let C := MaximumContactTimes X w
  let Y : NNReal → Omega → Real := fun t v => X (s+t) v-X s v
  let D := MaximumContactTimes Y w
  have hsingle (a : NNReal) : mu {a} = 0 := by
    have he : Real.toNNReal ⁻¹' ({a} : Set NNReal) ∩ Ici (0 : Real) = {(a : Real)} := by
      ext x
      simp only [mem_inter_iff,mem_preimage,mem_singleton_iff,mem_Ici]
      constructor
      · rintro ⟨hx,h0⟩
        have h := congrArg (fun y : NNReal => (y : Real)) hx
        simpa [Real.coe_toNNReal x h0] using h
      · intro hx
        subst x
        exact ⟨Real.toNNReal_coe,NNReal.coe_nonneg a⟩
    rw [Measure.map_apply measurable_real_toNNReal (measurableSet_singleton _),
      Measure.restrict_apply (measurable_real_toNNReal (measurableSet_singleton _)),he]
    exact measure_singleton _
  have hsplit : C ∩ Icc 0 (s+r) = (C ∩ Icc 0 s) ∪ (C ∩ Ioc s (s+r)) := by
    ext t
    simp only [mem_inter_iff,mem_Icc,mem_Ioc,mem_union]
    constructor
    · rintro ⟨hc,ht0,ht⟩
      by_cases h : t ≤ s
      · exact Or.inl ⟨hc,ht0,h⟩
      · exact Or.inr ⟨hc,lt_of_not_ge h,ht⟩
    · rintro (⟨hc,ht0,ht⟩ | ⟨hc,hts,ht⟩)
      · exact ⟨hc,ht0,ht.trans (le_add_right le_rfl)⟩
      · exact ⟨hc,zero_le,ht⟩
  have hd : Disjoint (C ∩ Icc 0 s) (C ∩ Ioc s (s+r)) := by
    rw [Set.disjoint_left]
    exact fun t ht hv => (not_lt_of_ge ht.2.2) hv.2.1
  have hsum : (g (s+r) : ENNReal) = (g s : ENNReal) + mu (C ∩ Ioc s (s+r)) := by
    rw [hOcc,hsplit,measure_union hd (hC.inter measurableSet_Ioc),← hOcc]
  have hle : g s ≤ g (s+r) := hg (le_add_right le_rfl)
  have he : ((g (s+r)-g s : NNReal) : ENNReal) = mu (C ∩ Ioc s (s+r)) := by
    apply (ENNReal.add_left_inj (a := (g s : ENNReal)) ENNReal.coe_ne_top).mp
    rw [← ENNReal.coe_add,tsub_add_cancel_of_le hle,hsum,add_comm]
  have hEq : (fun t : NNReal => s+t) '' (D ∩ Ioc 0 r) = C ∩ Ioc s (s+r) := by
    ext u
    constructor
    · rintro ⟨t,⟨htC,ht0,htr⟩,rfl⟩
      exact ⟨(WorkerC1.maximumRestartAtContact X w s hs hb t).2.mp htC,
        by simpa using add_lt_add_left ht0 s,add_le_add_right htr s⟩
    · rintro ⟨huC,hus,hur⟩
      let t := u-s
      have he : s+t = u := add_tsub_cancel_of_le hus.le
      refine ⟨t,⟨?_,?_,?_⟩,he⟩
      · apply (WorkerC1.maximumRestartAtContact X w s hs hb t).2.mpr
        rwa [he]
      · exact tsub_pos_of_lt hus
      · exact tsub_le_iff_right.mpr (by simpa [add_comm] using hur)
  have hEnd : mu (D ∩ Ioc 0 r) = mu (D ∩ Icc 0 r) := by
    apply le_antisymm
    · exact measure_mono (inter_subset_inter_right _ Ioc_subset_Icc_self)
    · have hsub : D ∩ Icc 0 r ⊆ (D ∩ Ioc 0 r) ∪ {0} := by
        intro t ht
        by_cases hz : t = 0
        · exact Or.inr (mem_singleton_iff.mpr hz)
        · exact Or.inl ⟨ht.1,bot_lt_iff_ne_bot.mpr hz,ht.2.2⟩
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hsingle,add_zero]))
  change ((g (s+r)-g s : NNReal) : ENNReal) = mu (D ∩ Icc 0 r)
  rw [he,← hEq,WorkerC3.physicalMeasureTranslate s (D ∩ Ioc 0 r)]
  exact hEnd
