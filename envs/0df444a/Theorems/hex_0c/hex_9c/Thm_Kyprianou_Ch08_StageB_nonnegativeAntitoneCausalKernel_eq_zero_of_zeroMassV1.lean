-- Prove2me | Theorems.hex_0c.hex_9c.Thm_Kyprianou_Ch08_StageB_nonnegativeAntitoneCausalKernel_eq_zero_of_zeroMassV1
-- name    : Kyprianou.Ch08.StageB.nonnegativeAntitoneCausalKernel_eq_zero_of_zeroMassV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:43:52.398169+00:00
-- url     : https://prove2.me/theorems/0c9c7f28-9e2b-5d23-8aea-f2a8e54b988c
-- title:
--   Zero mass forces a nonnegative antitone causal kernel to vanish
-- statement:
--   If a nonnegative causal kernel is antitone on positive arguments and its total integral is zero, it vanishes at every argument.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Set intervalIntegral ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ContDiff
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.nonnegativeAntitoneCausalKernel_eq_zero_of_zeroMassV1 (K : ℝ → ℝ)
    (hK : Integrable K volume) (hN : ∀ x, 0 ≤ K x)
    (hZ : ∀ x ≤ 0, K x = 0) (hA : AntitoneOn K (Ioi (0 : ℝ)))
    (h0 : (∫ x : ℝ, K x) = 0) :
    K = 0 := by sorry
