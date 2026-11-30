-- Prove2me | solution 1 for Kyprianou.Ch05.exponentialTiltFiniteSupported
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:26:45.654023+00:00
-- url     : https://prove2.me/submissions/15dfc185-f2ca-4937-bcf5-6ae3b4eedf94

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Exp
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Set Kyprianou.Ch05
open scoped ENNReal
set_option autoImplicit false

/-- Exponential tilting at a finite Laplace rate yields a finite measure supported on the nonnegative ray. -/
theorem solution (U : Measure Real) (s : Real) (hs : U (Iio 0) = 0)
    (hf : positiveLaplace U s < ⊤) :
    let V := U.withDensity (fun z : Real => ENNReal.ofReal (Real.exp (-s*z)))
    V univ < ⊤ ∧ V (Iio 0) = 0 := by
  dsimp
  constructor
  · rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact hf
  · rw [withDensity_apply _ measurableSet_Iio,Measure.restrict_eq_zero.mpr hs]
    simp
