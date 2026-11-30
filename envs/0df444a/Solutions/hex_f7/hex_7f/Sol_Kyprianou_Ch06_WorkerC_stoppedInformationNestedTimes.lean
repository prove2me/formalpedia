-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.stoppedInformationNestedTimes
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:30:34.918439+00:00
-- url     : https://prove2.me/submissions/5233fc4d-2c2f-47ca-ba8c-61d56b322ac7

import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set
open scoped NNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution {Ω : Type} (F : NNReal → MeasurableSpace Ω)
    (S T : Ω → WithTop NNReal)
    (hF : Monotone F) (hS : IsStopTime F S) (hT : IsStopTime F T)
    (hle : ∀ w, S w ≤ T w) :
    InformationAtStop F S ≤ InformationAtStop F T ∧
      @Measurable Ω (WithTop NNReal) (InformationAtStop F T) inferInstance S := by
  constructor
  · apply MeasurableSpace.generateFrom_le
    intro A hA
    apply MeasurableSpace.measurableSet_generateFrom
    intro t
    have he : A ∩ {w | T w ≤ (t : WithTop NNReal)} =
        (A ∩ {w | S w ≤ (t : WithTop NNReal)}) ∩ {w | T w ≤ (t : WithTop NNReal)} := by
      ext w
      simp only [mem_inter_iff,mem_ofPred_eq]
      exact ⟨fun h => ⟨⟨h.1,(hle w).trans h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
    rw [he]
    exact (hA t).inter (hT t)
  · apply measurable_of_Iic
    intro r
    cases r using WithTop.recTopCoe with
    | top => simp
    | coe r =>
      apply MeasurableSpace.measurableSet_generateFrom
      intro t
      by_cases h : r ≤ t
      · exact (hF h _ (hS r)).inter (hT t)
      · have he : S ⁻¹' Iic (r : WithTop NNReal) ∩ {w | T w ≤ (t : WithTop NNReal)} =
            {w | T w ≤ (t : WithTop NNReal)} := by
          ext w
          simp only [mem_inter_iff,mem_preimage,mem_Iic,mem_ofPred_eq]
          exact ⟨fun h => h.2,fun hw => ⟨(hle w).trans (hw.trans (WithTop.coe_le_coe.mpr (le_of_not_ge h))),hw⟩⟩
        rw [he]
        exact hT t
