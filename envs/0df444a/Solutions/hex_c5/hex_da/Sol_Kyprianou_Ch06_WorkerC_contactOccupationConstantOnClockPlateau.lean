-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.contactOccupationConstantOnClockPlateau
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T16:42:31.474374+00:00
-- url     : https://prove2.me/submissions/ac5a450f-b337-4d47-b6e3-6d5258c5ce2a

import Mathlib.MeasureTheory.Measure.Support
import Theorems.hex_80.hex_fa.Thm_Kyprianou_Ch06_Bridges_clockPlateauInteriorNoContactV2
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

/-- Nonatomic physical occupation is constant on every local-time plateau. -/
theorem solution {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega)
    (hL : HasLocalTimeSupportAtMaximum X L w)
    (μ : Measure NNReal) (hμ : ∀ x : NNReal, μ {x} = 0)
    (a b : NNReal) (hab : a ≤ b) (he : L a w = L b w) :
    μ (MaximumContactTimes X w ∩ Icc 0 a) =
      μ (MaximumContactTimes X w ∩ Icc 0 b) := by
  let C := MaximumContactTimes X w
  have hnull : μ (C ∩ Ioc a b) = 0 := by
    apply measure_mono_null (t := {b})
    · intro r hr
      rw [mem_singleton_iff]
      by_contra hn
      have hlt : r < b := lt_of_le_of_ne hr.2.2 hn
      exact (Kyprianou.Ch06.Bridges.clockPlateauInteriorNoContactV2
        X L w a r b (L a w) hr.2.1 hlt ⟨rfl,he.symm⟩ hL) hr.1
    · exact hμ b
  have hsplit : C ∩ Icc 0 b = (C ∩ Icc 0 a) ∪ (C ∩ Ioc a b) := by
    ext r
    simp only [mem_inter_iff,mem_Icc,mem_Ioc,mem_union]
    constructor
    · rintro ⟨hc,hr0,hrb⟩
      by_cases hr : r ≤ a
      · exact Or.inl ⟨hc,hr0,hr⟩
      · exact Or.inr ⟨hc,lt_of_not_ge hr,hrb⟩
    · rintro (⟨hc,h0,ha⟩ | ⟨hc,ha,hb⟩)
      · exact ⟨hc,h0,ha.trans hab⟩
      · exact ⟨hc,zero_le,hb⟩
  change μ (C ∩ Icc 0 a) = μ (C ∩ Icc 0 b)
  apply le_antisymm
  · exact measure_mono (fun r hr => ⟨hr.1,hr.2.1,hr.2.2.trans hab⟩)
  · rw [hsplit]
    exact (measure_union_le _ _).trans (by rw [hnull,add_zero])
