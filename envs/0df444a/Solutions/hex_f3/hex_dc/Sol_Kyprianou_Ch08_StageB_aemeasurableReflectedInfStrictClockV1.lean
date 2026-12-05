-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.aemeasurableReflectedInfStrictClockV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:43:03.565827+00:00
-- url     : https://prove2.me/submissions/6f833ce2-a9e0-4e0b-8867-9c41c680c1d6

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_31.hex_c4.Thm_Kyprianou_Ch08_StageB_reflectedInfStrictClockCountablePairsV1
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (hcd : ∀ᵐ w ∂P, IsCadlag (fun t => X t w))
    (hm : ∀ t, AEMeasurable (X t) P) (x a : ℝ) (ha : 0 < a) :
    AEMeasurable (reflectedInfExit X x a) P := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  letI : Countable S := hSc.to_subtype
  obtain ⟨hR, hRep⟩ := reflectedInfStrictClockCountablePairsV1 S hSd x a ha
  let Z : Ω → S → ℝ := fun w s => X s.1 w
  have hZ : AEMeasurable Z P := aemeasurable_pi_lambda _ (fun s => hm s.1)
  apply (hR.comp_aemeasurable hZ).congr
  filter_upwards [hcd] with w hw
  have hneg : IsCadlag (fun t => -X t w) := by
    intro t
    refine ⟨(hw t).1.neg, ?_⟩
    obtain ⟨l, hl⟩ := (hw t).2
    exact ⟨-l, hl.neg⟩
  have hb (t : ℝ≥0) : BddBelow {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = X s w} := by
    obtain ⟨B, hB⟩ := Kyprianou.Ch01.cadlag_runningSup_bddAbove (fun s => -X s w) hneg t
    refine ⟨-B, ?_⟩
    rintro z ⟨s, hs, rfl⟩
    exact neg_le.mp (hB ⟨s, hs, rfl⟩)
  exact (hRep (fun s => X s w) (fun t => (hw t).1) hb).symm
