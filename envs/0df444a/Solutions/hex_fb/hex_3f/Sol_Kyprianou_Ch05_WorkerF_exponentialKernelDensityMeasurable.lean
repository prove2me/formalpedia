-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.exponentialKernelDensityMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:59:40.447172+00:00
-- url     : https://prove2.me/submissions/c54ad750-bd9d-4be5-941b-0fc3068bf135

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false


/-- The full weighted jump-kernel density is measurable. -/
theorem solution
    (Pi : Measure ℝ) (a η : ℝ) :
    Measurable (fun v : ℝ =>
      ENNReal.ofReal (a * Real.exp (-a*v) / η) *
        (∫⁻ z in Ioi v, ENNReal.ofReal (Real.exp (a*z)) ∂Pi)) := by
  apply Measurable.mul
  · fun_prop
  · apply Antitone.measurable
    intro x y hxy
    exact lintegral_mono_set (Ioi_subset_Ioi hxy)
