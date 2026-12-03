-- Prove2me | Theorems.hex_1a.hex_22.Thm_stoppedExcursionAdjacentWindowFactorisationV8
-- name    : stoppedExcursionAdjacentWindowFactorisationV8
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T08:04:54.223155+00:00
-- url     : https://prove2.me/theorems/1a22f3f7-8b14-5544-af96-86e0df1d8b20
-- title:
--   Adjacent excursion windows factor on survival
-- statement:
--   The joint surviving law of a prefix and the next shifted window factors into the two separate surviving window laws.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, linked stopped excursion coupling

import Definitions.hex_f8.hex_fd.Def_StrictTailRegeneration
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem stoppedExcursionAdjacentWindowFactorisationV8
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (life : Ω → WithTop NNReal) (term : Ω → Option ExcursionMarkV2)
    (config : Ω → Measure (NNReal × ExcursionMarkV2))
    (hReg : StrictTailRegeneration P life term config)
    (s u : NNReal) (A C : Set (Measure (NNReal × ExcursionMarkV2)))
    (hA : MeasurableSet A) (hC : MeasurableSet C) :
    let prior (r : NNReal) (w : Ω) :=
      (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ r}
    let shifted (w : Ω) :=
      ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a => (a.1-s,a.2))
    let window (w : Ω) := (shifted w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ u}
    P {w | ((s+u : NNReal) : WithTop NNReal) < life w ∧ prior s w ∈ A ∧ window w ∈ C} =
      P {w | (s : WithTop NNReal) < life w ∧ prior s w ∈ A} *
      P {w | (u : WithTop NNReal) < life w ∧ prior u w ∈ C} := by sorry
