-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.jumpKernelFiniteActivityBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:28:50.543822+00:00
-- url     : https://prove2.me/submissions/5b3ed8ce-025f-42eb-aa9a-63e2c3b1bd60

import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05

/-- Bound the positive-jump passage kernel by the total positive jump mass times the potential mass of the admissible lower interval. -/
theorem solution
    (V Pi : Measure ℝ) (x : ℝ) :
    jumpPotentialKernel V Pi x (Ioi 0) (Icc 0 x) ≤ Pi (Ioi 0) * V (Icc 0 x) := by
  classical
  unfold jumpPotentialKernel
  calc
    _ ≤ ∫⁻ v in Icc (0 : ℝ) x, Pi (Ioi 0) ∂V := by
      apply setLIntegral_mono measurable_const
      intro v hv
      calc
        _ ≤ ∫⁻ _ in Ioi (x-v), (1 : ENNReal) ∂Pi := by
          apply lintegral_mono
          intro z
          dsimp only
          split_ifs <;> simp
        _ = Pi (Ioi (x-v)) := by rw [lintegral_const,Measure.restrict_apply_univ,one_mul]
        _ ≤ Pi (Ioi 0) := measure_mono (Ioi_subset_Ioi (sub_nonneg.mpr hv.2))
    _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ]
