-- Prove2me | solution 1 for stoppedExcursionTerminalTestOnSurvivalV8
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T08:03:55.47469+00:00
-- url     : https://prove2.me/submissions/3ed22021-3106-4149-bc54-354ce8e719cf

import Definitions.hex_f8.hex_fd.Def_StrictTailRegeneration
import Definitions.hex_c2.hex_31.Def_SurvivalLaw
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (life : Ω → WithTop NNReal) (term : Ω → Option ExcursionMarkV2)
    (config : Ω → Measure (NNReal × ExcursionMarkV2))
    (hReg : StrictTailRegeneration P life term config)
    (s : NNReal) (A : Set (Measure (NNReal × ExcursionMarkV2))) (hA : MeasurableSet A)
    (C : Set (Option ExcursionMarkV2)) (hC : MeasurableSet C) :
    P {w | (s : WithTop NNReal) < life w ∧
      (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A ∧ term w ∈ C} =
    P {w | (s : WithTop NNReal) < life w ∧
      (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} *
      P {w | term w ∈ C} := by
  let E := NNReal × ExcursionMarkV2
  let B : Set (WithTop NNReal × Option ExcursionMarkV2 × Measure E) := {z | z.2.1 ∈ C}
  have hB : MeasurableSet B := (measurable_fst.comp measurable_snd) hC
  exact hReg s A B hA hB

