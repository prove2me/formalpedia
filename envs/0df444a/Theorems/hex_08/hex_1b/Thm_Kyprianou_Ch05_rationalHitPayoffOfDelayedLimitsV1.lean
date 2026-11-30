-- Prove2me | Theorems.hex_08.hex_1b.Thm_Kyprianou_Ch05_rationalHitPayoffOfDelayedLimitsV1
-- name    : Kyprianou.Ch05.rationalHitPayoffOfDelayedLimitsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:24:39.44405+00:00
-- url     : https://prove2.me/theorems/081b9400-ba80-557f-94a6-194f5cec99cb
-- title:
--   Canonical rational payoff from delayed hitting limits
-- statement:
--   Right continuity and exact delayed closed-hit approximation identify the explicit jointly measurable rational clock payoff with the actual positive-time discounted hitting payoff.
-- source:
--   Kyprianou (2006), Chapter 3; Bretagnolle (1971), Theorem 3

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Theorems.hex_a9.hex_23.Thm_Kyprianou_Ch03_positiveHitInfDelayedClosedV1
import Theorems.hex_f7.hex_51.Thm_Kyprianou_Ch05_delayedOpenHitInfRationalV1
import Theorems.hex_e8.hex_23.Thm_Kyprianou_Ch05_discountedHitPayoffInfV1
open MeasureTheory Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.rationalHitPayoffOfDelayedLimitsV1 (f : ℝ≥0 → ℝ) (x : ℝ)
    (hr : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hl : ∀ j : ℕ,
      (⨆ n : ℕ, sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) ''
        {t | 1 / ((j : ℝ≥0) + 1) ≤ t ∧
          f t ∈ Metric.thickening (1 / ((n : ℝ) + 1)) {x}})) =
      sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) ''
        {t | 1 / ((j : ℝ≥0) + 1) ≤ t ∧ f t = x})) :
    let A : ℝ≥0∞ := ⨅ j : ℕ, ⨆ n : ℕ, ⨅ q : ℚ,
      if 1 / ((j : ℝ≥0) + 1) ≤ Real.toNNReal q ∧
        |f (Real.toNNReal q) - x| < 1 / ((n : ℝ) + 1)
      then (Real.toNNReal q : ℝ≥0∞) else ⊤
    (if A = ⊤ then 0 else ENNReal.ofReal (Real.exp (-A.toReal))) =
      ⨆ t : Ioi (0 : ℝ≥0),
        if f t = x then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 := by sorry
