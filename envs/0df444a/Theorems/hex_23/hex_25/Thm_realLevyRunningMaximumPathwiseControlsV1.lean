-- Prove2me | Theorems.hex_23.hex_25.Thm_realLevyRunningMaximumPathwiseControlsV1
-- name    : realLevyRunningMaximumPathwiseControlsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T00:07:17.17824+00:00
-- url     : https://prove2.me/theorems/23250357-73f8-5215-b0f3-d455756e3f43
-- title:
--   The real Lévy running maximum is nonnegative, increasing and right-continuous
-- statement:
--   Almost every real Lévy path starts at zero, is right-continuous, is bounded above on every finite prefix, and has a nonnegative nondecreasing right-continuous running maximum.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_f0.hex_c2.Thm_AvramDividend_Classical_runningSup_right_continuous_of_right_continuous
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped NNReal Topology
set_option autoImplicit false

theorem realLevyRunningMaximumPathwiseControlsV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X) :
    ∀ᵐ w ∂P, X 0 w = 0 ∧
      (∀ t : NNReal, ContinuousWithinAt (fun u => X u w) (Ici t) t) ∧
      (∀ t : NNReal, BddAbove ((fun u => X u w) '' Icc 0 t)) ∧
      (∀ t : NNReal, 0 ≤ runningMaximum X t w) ∧
      Monotone (fun t => runningMaximum X t w) ∧
      (∀ t : NNReal, ContinuousWithinAt (fun u => runningMaximum X u w) (Ici t) t) := by sorry
