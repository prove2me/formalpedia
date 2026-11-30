-- Prove2me | Theorems.hex_39.hex_d1.Thm_GrothendieckBessel_diskProductSampleMeasure_moment_of_mem
-- name    : GrothendieckBessel.diskProductSampleMeasure_moment_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:44:00.913772+00:00
-- url     : https://prove2.me/theorems/39d19e50-d41b-563c-ba7d-4e09752e4f50
-- title:
--   Grothendieck Bessel: disk Product Sample Measure moment of mem
-- statement:
--   Moments of the finite disk-product sample agree with the original finite
--   coordinate functions for coordinates in the finite coordinate set.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ProbabilityMoments.lean#L272-L297
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ProbabilityMoments.lean#L272-L297

import Definitions.hex_35.hex_60.Def_Lean_Code_FiniteBlackBox
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.Prokhorov
import Definitions.hex_65.hex_af.Def_Lean_Code_ProbabilityMoments
set_option autoImplicit true
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators ComplexConjugate ENNReal BoundedContinuousFunction
open GrothendieckBessel

theorem GrothendieckBessel.diskProductSampleMeasure_moment_of_mem
    {J : Type*} [Countable J] [DecidableEq J]
    {T : Finset J}
    {a : {j // j ∈ T} → ℝ → ℂ}
    {ha_bound : ∀ j t, t ∈ unitInterval → ‖a j t‖ ≤ 1}
    {ha_meas : ∀ j, AEStronglyMeasurable (a j) (μOn unitInterval)}
    {j k : J} (hj : j ∈ T) (hk : k ∈ T) :
    ∫ x, diskMomentBCF j k x
        ∂((diskProductSampleMeasure T a ha_bound ha_meas :
          ProbabilityMeasure (ClosedComplexUnitDiskProduct J)) :
          Measure (ClosedComplexUnitDiskProduct J)) =
      l2InnerOn unitInterval (a ⟨j, hj⟩) (a ⟨k, hk⟩) := by sorry
