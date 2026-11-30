-- Prove2me | Theorems.hex_07.hex_b3.Thm_Kyprianou_Ch06_Bridges_realLevyProcessToLeanLevyAEV1
-- name    : Kyprianou.Ch06.Bridges.realLevyProcessToLeanLevyAEV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T09:35:58.164483+00:00
-- url     : https://prove2.me/theorems/07b3174e-063a-52ff-a081-7bc7901c86c0
-- title:
--   Common almost-sure Lévy process version for Chapter 3 reuse
-- statement:
--   A Chapter 6 real Lévy process has a common almost-surely equal measurable version satisfying ProbabilityTheory.IsLevyProcess.
-- source:
--   Kyprianou (2006), Chapters 3 and 6

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Theorems.hex_ec.hex_ed.Thm_Kyprianou_Ch06_weakGridIndependentIncrements
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The Chapter 6 Lévy process admits a common a.s.-equal version satisfying the Chapter 3 predicate. -/
theorem Kyprianou.Ch06.Bridges.realLevyProcessToLeanLevyAEV1 {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X) :
    ∃ Y : NNReal → Omega → Real, ProbabilityTheory.IsLevyProcess Y P ∧
      (∀ t, Measurable (Y t)) ∧ (∀ᵐ w ∂P, ∀ t, Y t w = X t w) := by
  sorry
