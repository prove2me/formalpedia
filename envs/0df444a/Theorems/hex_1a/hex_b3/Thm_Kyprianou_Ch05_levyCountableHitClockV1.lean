-- Prove2me | Theorems.hex_1a.hex_b3.Thm_Kyprianou_Ch05_levyCountableHitClockV1
-- name    : Kyprianou.Ch05.levyCountableHitClockV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:29:07.755622+00:00
-- url     : https://prove2.me/theorems/1ab3771d-6303-568e-8c04-9d5ad9714772
-- title:
--   The infimum of positive singleton hitting clocks over a countable family is a stopping time.
-- statement:
--   The infimum of positive singleton hitting clocks over a countable family is a stopping time.
-- source:
--   Kyprianou (2006), Exercise 5.9; Bretagnolle (1971), Theorem 3

import Mathlib.Probability.Process.Stopping
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.levyCountableHitClockV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (y : ℕ → ℝ) :
    IsStoppingTime F (fun w => ⨅ n : ℕ, Kyprianou.Ch03.firstHittingTime X {y n} w) := by sorry
