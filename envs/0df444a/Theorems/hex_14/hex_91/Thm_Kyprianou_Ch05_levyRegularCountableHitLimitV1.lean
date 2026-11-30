-- Prove2me | Theorems.hex_14.hex_91.Thm_Kyprianou_Ch05_levyRegularCountableHitLimitV1
-- name    : Kyprianou.Ch05.levyRegularCountableHitLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:56:49.739629+00:00
-- url     : https://prove2.me/theorems/1491ae6f-1b18-57d2-a9ac-fa15d4eab045
-- title:
--   Discounted opposite-level limit for a regular countable set
-- statement:
--   Use finite minima of singleton hitting clocks in each tail. Cap on a summably rare failure event. Apply discounted Markov at these clocks and dominated convergence.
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

theorem Kyprianou.Ch05.levyRegularCountableHitLimitV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (H : ℝ → ℝ≥0∞)
    (hH : ∀ z, H z = ∫⁻ w, ⨆ t : Ioi (0 : ℝ≥0),
      if X t w = z then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂P)
    (y : ℕ → ℝ) (hy : ∀ n, y n ≠ 0)
    (hy0 : Tendsto y atTop (nhds 0))
    (hreg : P {w | (⨅ n : ℕ, Kyprianou.Ch03.firstHittingTime X {y n} w) = 0} = 1)
    (b : ℝ) (hb : Tendsto (fun n => (H (-y n)).toReal) atTop (nhds b)) :
    b = (H 0).toReal := by sorry
