-- Prove2me | Theorems.hex_17.hex_9e.Thm_Kyprianou_Ch05_levyCountableHitRegularZeroOneV1
-- name    : Kyprianou.Ch05.levyCountableHitRegularZeroOneV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:31:35.882316+00:00
-- url     : https://prove2.me/theorems/179ef8ca-4eaa-45f0-b299-de54f0450979
-- title:
--   Regularity of a countable family of levels is a zero-one event for a Levy process.
-- statement:
--   Regularity of a countable family of levels is a zero-one event for a Levy process.
-- source:
--   Kyprianou (2006), Exercise 5.9; Bretagnolle (1971), Theorem 3

import Mathlib.Probability.Process.Stopping
import Mathlib.Analysis.SpecialFunctions.Exp
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.levyCountableHitRegularZeroOneV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (y : ℕ → ℝ)
    :
    let B := {w | (⨅ n : ℕ, Kyprianou.Ch03.firstHittingTime X {y n} w) = 0}
    P B = 0 ∨ P B = 1 := by sorry
