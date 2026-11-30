-- Prove2me | Theorems.hex_2b.hex_be.Thm_Kyprianou_Ch05_levyDiscountedNearZeroMeanV1
-- name    : Kyprianou.Ch05.levyDiscountedNearZeroMeanV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:56:47.915819+00:00
-- url     : https://prove2.me/theorems/2bbe3ad0-1427-589c-ab91-ba91b2924c1b
-- title:
--   Discounted hitting means at shrinking deterministic restart times
-- statement:
--   Restart at deterministic times s n; the discounted strictly-future zero-hit payoff tends to the positive-time zero-hit payoff. Remove the vanishing deterministic exponential discount using boundedness.
-- source:
--   Bretagnolle (1971), pp. 25–28, Lemmas 1, 4 and Theorem 2; Kyprianou (2006), Exercise 5.9

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.levyDiscountedNearZeroMeanV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (H : ℝ → ℝ≥0∞)
    (hH : ∀ z, H z = ∫⁻ w, ⨆ t : Ioi (0 : ℝ≥0),
      if X t w = z then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂P)
    (s : ℕ → ℝ≥0) (hs : Tendsto s atTop (nhds 0)) :
    Tendsto (fun n => ∫⁻ w, H (-X (s n) w) ∂P) atTop (nhds (H 0)) := by sorry
