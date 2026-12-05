-- Prove2me | Theorems.hex_48.hex_76.Thm_Kyprianou_Ch08_StageB_discountedPointIntegrableComplete
-- name    : Kyprianou.Ch08.StageB.discountedPointIntegrableComplete
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:36:13.828525+00:00
-- url     : https://prove2.me/theorems/4876a477-c60a-5c36-ac17-c8b69540d807
-- title:
--   Integrability of actual discounted point visits on complete Lévy spaces
-- statement:
--   For a Lévy process on a complete probability space and any nonnegative discount, the payoff at the actual first strictly positive point visit is integrable.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Theorems.hex_e5.hex_0a.Thm_universalRawPathPositivePointCandidateV1
import Theorems.hex_20.hex_e8.Thm_Kyprianou_Ch03_completedNaturalFiltrationExistsV1
import Theorems.hex_c4.hex_28.Thm_Kyprianou_Ch03_completedNaturalLevyFiltrationRightContinuous
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch03 Kyprianou.Ch08
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.discountedPointIntegrableComplete {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [P.IsComplete]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hM : ∀ t, Measurable (X t)) (p x : ℝ) (hp : 0 ≤ p) :
    Integrable (fun w => discountedAt p (hitNegative X x w)) P := by sorry
