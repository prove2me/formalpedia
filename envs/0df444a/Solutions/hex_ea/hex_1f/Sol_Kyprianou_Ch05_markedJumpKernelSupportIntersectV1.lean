-- Prove2me | solution 1 for Kyprianou.Ch05.markedJumpKernelSupportIntersectV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T19:18:26.487797+00:00
-- url     : https://prove2.me/submissions/5d9d0d80-7e0f-4ff9-9f05-0a7ce2e41346

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Probability.ConditionalProbability
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- Intersecting the jump kernel marks with their feasible ranges leaves its mass unchanged. -/
theorem solution (U Pi : Measure Real) (x : Real) (A B : Set Real) :
    jumpPotentialKernel U Pi x A B =
      jumpPotentialKernel U Pi x (A ∩ Ioi 0) (B ∩ Icc 0 x) := by
  classical
  unfold jumpPotentialKernel
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := U) measurableSet_Icc] with v hv
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := Pi) measurableSet_Ioi] with z hz
  have h1 : z-(x-v) ∈ Ioi (0 : Real) := by
    change 0 < z-(x-v)
    exact sub_pos.mpr (show x-v < z from hz)
  have h2 : x-v ∈ Icc (0 : Real) x := ⟨sub_nonneg.mpr hv.2,sub_le_self _ hv.1⟩
  simp only [mem_inter_iff,h1,h2,and_true]
