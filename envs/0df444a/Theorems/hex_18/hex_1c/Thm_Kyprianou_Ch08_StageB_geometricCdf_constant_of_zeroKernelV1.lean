-- Prove2me | Theorems.hex_18.hex_1c.Thm_Kyprianou_Ch08_StageB_geometricCdf_constant_of_zeroKernelV1
-- name    : Kyprianou.Ch08.StageB.geometricCdf_constant_of_zeroKernelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:39:16.077077+00:00
-- url     : https://prove2.me/theorems/181c633f-9d33-5bf5-bea2-18b00b27cd29
-- title:
--   A zero kernel has constant unit geometric cumulative
-- statement:
--   A zero kernel has constant unit geometric cumulative.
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

theorem Kyprianou.Ch08.StageB.geometricCdf_constant_of_zeroKernelV1 (κ U : ℝ → ℝ) (m : Measure ℝ) (M : ℕ → Measure ℝ)
    (hκ : κ = 0) (hm : m = Measure.sum M)
    (hM0 : M 0 = Measure.dirac (0 : ℝ))
    (hMrec : ∀ n, M (n+1) = (volume.withDensity (fun x => ENNReal.ofReal (κ x))).conv (M n))
    (hU : ∀ x ≥ 0, U x = (m (Iic x)).toReal) :
    ∀ x ≥ 0, U x = 1 := by sorry
