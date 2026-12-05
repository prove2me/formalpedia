-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_gou_ambient_complete
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:35:25.406074+00:00
-- url     : https://prove2.me/submissions/472b8a45-b65c-44b8-ac88-663de11b9597

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Measure.NullMeasurable

open MeasureTheory ProbabilityTheory Set Kyprianou.Ch08
open scoped NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (M : GOUInput Ω P) : P.IsComplete := by
  rw [Measure.isComplete_iff]
  intro S hS
  have hNat : Kyprianou.Ch03.IsCompletedNaturalFiltration P M.driver.X M.filtration :=
    M.filtrationIsCompletedNatural
  apply (M.filtration.le 0) S
  let A : Set (Set Ω) := {U | ∃ N : Set Ω, MeasurableSet N ∧ P N = 0 ∧ U ⊆ N}
  have hIncl : MeasurableSpace.generateFrom A ≤ M.filtration 0 := by
    rw [hNat 0]
    exact le_sup_right
  apply hIncl S
  exact MeasurableSpace.measurableSet_generateFrom
    ⟨toMeasurable P S,measurableSet_toMeasurable P S,
      (measure_toMeasurable S).trans hS,subset_toMeasurable P S⟩
