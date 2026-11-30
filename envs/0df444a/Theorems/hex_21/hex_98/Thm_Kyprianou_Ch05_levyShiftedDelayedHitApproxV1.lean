-- Prove2me | Theorems.hex_21.hex_98.Thm_Kyprianou_Ch05_levyShiftedDelayedHitApproxV1
-- name    : Kyprianou.Ch05.levyShiftedDelayedHitApproxV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:26:47.216231+00:00
-- url     : https://prove2.me/theorems/21981f71-f5fe-48fc-ba25-62bced605e58
-- title:
--   Shifted relative delayed hitting approximation at an extended stop
-- statement:
--   At any finite extended stopping time of a Levy process, reciprocal-delayed open neighbourhood clocks for the shifted future converge to the relative closed singleton hitting clock almost surely.
-- source:
--   Kyprianou (2006), Chapter 3; Bretagnolle (1971), Theorem 3

import Mathlib.Data.ENNReal.Operations
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Probability.Process.Stopping
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.levyShiftedDelayedHitApproxV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) (x : ℝ) :
    ∀ᵐ w ∂P, τ w ≠ ⊤ → ∀ j : ℕ,
      (⨆ n : ℕ, sInf ((fun u : ℝ≥0 => (u : WithTop ℝ≥0)) ''
        {u | 1 / ((j : ℝ≥0) + 1) ≤ u ∧
          X ((τ w).untopD 0 + u) w ∈ Metric.thickening (1 / ((n : ℝ) + 1)) {x}})) =
      sInf ((fun u : ℝ≥0 => (u : WithTop ℝ≥0)) ''
        {u | 1 / ((j : ℝ≥0) + 1) ≤ u ∧ X ((τ w).untopD 0 + u) w = x}) := by sorry
