-- Prove2me | Theorems.hex_48.hex_b8.Thm_Kyprianou_Ch05_positivePoissonFixedTimeSliceZeroV1GenericV1
-- name    : Kyprianou.Ch05.positivePoissonFixedTimeSliceZeroV1GenericV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:42:26.926665+00:00
-- url     : https://prove2.me/theorems/48b82a67-4776-4ce3-b006-dae8cd5540e1
-- title:
--   positivePoissonFixedTimeSliceZeroV1GenericV1
-- statement:
--   Weighted or generic mark-space extension of the verified scalar Poisson jump construction.
-- source:
--   Kyprianou (2006), Exercise 5.4, common Poisson measure and time fibres.

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_20.hex_6e.Def_Kyprianou_Ch04_PoissonCompensationSetting
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory ProbabilityTheory Filter Set Complex Topology Kyprianou.Ch05
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.positivePoissonFixedTimeSliceZeroV1GenericV1
    {E : Type} [MeasurableSpace E] [Nonempty E]
    {Lambda : Type} [MeasurableSpace Lambda]
    (Q : Measure Lambda) [IsProbabilityMeasure Q]
    (Pi : Measure E) [SigmaFinite Pi]
    (K : ℕ → Lambda → ℕ) (Z : ℕ → ℕ → Lambda → ℝ × E)
    (hd : IsPoissonPointFamily K Z ((volume : Measure ℝ).prod Pi) Q)
    (t : ℝ) :
    ∀ᵐ w ∂Q, poissonRandomMeasure K Z w ({t} ×ˢ (univ : Set E)) = 0 := by sorry
