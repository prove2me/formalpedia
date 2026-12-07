-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_stopped_history_event_remains_admissible_on_finite_cutoff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:09:19.279377+00:00
-- url     : https://prove2.me/submissions/fc8a2fed-6083-4fb7-afbd-376f6bf1968a

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Process.Stopping

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open Kyprianou.Ch10
set_option autoImplicit false

theorem solution
    {Ω : Type*} [m : MeasurableSpace Ω] (F : Filtration Time m)
    (θ : Ω → Mass) (hθ : IsStoppingTime F θ) (a : Time) :
    ∃ hσ : IsStoppingTime F (fun w => ((min (a : Mass) (θ w)).toNNReal : WithTop Time)),
      ∀ A : Set Ω, MeasurableSet[hθ.measurableSpace] A →
        MeasurableSet[hσ.measurableSpace] (A ∩ {w | θ w ≤ (a : Mass)}) := by
  let σ (w : Ω) : Time := (min (a : Mass) (θ w)).toNNReal
  have hc (w : Ω) : (σ w : Mass) = min (a : Mass) (θ w) :=
    ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))
  have hSet (t : Time) : {w | (σ w : WithTop Time) ≤ t} = {w | (a : Mass) ≤ (t : Mass)} ∪
      {w | θ w ≤ (t : Mass)} := by
    ext w
    simp only [mem_setOf_eq,mem_union,WithTop.coe_le_coe]
    rw [← ENNReal.coe_le_coe,hc,min_le_iff]
  have hσ : IsStoppingTime F (fun w => (σ w : WithTop Time)) := by
    intro t
    rw [hSet]
    exact (MeasurableSet.const _).union (hθ t)
  refine ⟨hσ,?_⟩
  intro A hA
  have hSlice (t : Time) : MeasurableSet[F t] (A ∩ {w | θ w ≤ (t : Mass)}) :=
    ((hθ.measurableSet A).mp hA).2 t
  apply (hσ.measurableSet _).mpr
  refine ⟨(le_iSup (fun t : Time => F t) a) _ (hSlice a),?_⟩
  intro t
  by_cases h : a ≤ t
  · exact (F.mono h _ (hSlice a)).inter (hσ t)
  · have hlt : t < a := lt_of_not_ge h
    have H : (A ∩ {w | θ w ≤ (a : Mass)}) ∩ {w | (σ w : WithTop Time) ≤ t} =
        A ∩ {w | θ w ≤ (t : Mass)} := by
      rw [hSet]
      ext w
      simp only [mem_inter_iff,mem_union,mem_setOf_eq,ENNReal.coe_le_coe,h,false_or]
      have h' : θ w ≤ (t : Mass) → θ w ≤ (a : Mass) :=
        fun z => z.trans (ENNReal.coe_le_coe.mpr hlt.le)
      exact ⟨fun z => ⟨z.1.1,z.2⟩,fun z => ⟨⟨z.1,h' z.2⟩,z.2⟩⟩
    rw [H]
    exact hSlice t
