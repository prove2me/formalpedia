-- Prove2me | Theorems.hex_13.hex_43.Thm_Kyprianou_Ch08_StageB_affineExponentialMultiplier_contDiffOn_iffV1
-- name    : Kyprianou.Ch08.StageB.affineExponentialMultiplier_contDiffOn_iffV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:39:47.988841+00:00
-- url     : https://prove2.me/theorems/134305d4-84a0-529d-9eee-965c279be784
-- title:
--   An affine exponential change preserves local smoothness
-- statement:
--   An affine exponential change preserves local smoothness.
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

theorem Kyprianou.Ch08.StageB.affineExponentialMultiplier_contDiffOn_iffV1 (F T : ℝ → ℝ) (a θ b : ℝ) (ha : a ≠ 0) (n : ℕ) (s : Set ℝ)
    (hEq : ∀ x ∈ s, T x = a * Real.exp (θ*x) * (F x + b)) :
    ContDiffOn ℝ n F s ↔ ContDiffOn ℝ n T s := by sorry
