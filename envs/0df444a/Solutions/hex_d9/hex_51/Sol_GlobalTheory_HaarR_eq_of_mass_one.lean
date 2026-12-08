-- Prove2me | solution 1 for GlobalTheory.HaarR.eq_of_mass_one
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:48:15.443834+00:00
-- url     : https://prove2.me/submissions/7c8d404a-6b92-44eb-a0d0-ba479fa234f5

import Mathlib.MeasureTheory.Measure.Haar.Unique

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal NNReal

theorem solution {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
    (κ μ : Measure G) [μ.IsHaarMeasure] [IsFiniteMeasureOnCompacts κ]
    [κ.IsMulLeftInvariant] (S : Set G) (hS : μ S = 1) (hκ : κ S = 1) : κ = μ := by
  have h := Measure.isMulLeftInvariant_eq_smul κ μ
  have hc : (Measure.haarScalarFactor κ μ : ℝ≥0∞) = 1 := by
    have hs := congrArg (fun ν : Measure G => ν S) h
    change κ S = (Measure.haarScalarFactor κ μ : ℝ≥0∞) * μ S at hs
    rw [hκ, hS, mul_one] at hs
    exact hs.symm
  have hc' : Measure.haarScalarFactor κ μ = 1 := by
    exact_mod_cast hc
  simpa [hc'] using h
