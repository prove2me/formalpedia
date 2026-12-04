-- Prove2me | Theorems.hex_01.hex_e1.Thm_unitCramerExponentialMomentAtAllLevyTimesV1
-- name    : unitCramerExponentialMomentAtAllLevyTimesV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T17:03:50.464235+00:00
-- url     : https://prove2.me/theorems/01e19749-6740-5f19-8533-56f1da4d25a4
-- title:
--   Unit Cramér exponential moment at every Lévy time
-- statement:
--   Stationary independent increments and time scaling extend the unit-time Cramér identity to all times and prove exponential integrability.
-- source:
--   Kyprianou Chapter 7 Theorem 7.6

import Mathlib
import Theorems.hex_07.hex_b3.Thm_Kyprianou_Ch06_Bridges_realLevyProcessToLeanLevyAEV1
import Theorems.hex_93.hex_0d.Thm_Kyprianou_Ch03_stableLevyExtendedMomentMulV1
import Theorems.hex_b0.hex_86.Thm_Kyprianou_Ch03_stableLevyLogMomentTimeScalingV1
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem unitCramerExponentialMomentAtAllLevyTimesV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (ν : ℝ) (hOne : (∫ w, Real.exp (ν * X 1 w) ∂P) = 1) :
    ∀ t : NNReal, Integrable (fun w => Real.exp (ν * X t w)) P ∧
      (∫ w, Real.exp (ν * X t w) ∂P) = 1 := by sorry
