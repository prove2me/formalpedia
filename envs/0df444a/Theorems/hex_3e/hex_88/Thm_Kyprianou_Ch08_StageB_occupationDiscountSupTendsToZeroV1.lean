-- Prove2me | Theorems.hex_3e.hex_88.Thm_Kyprianou_Ch08_StageB_occupationDiscountSupTendsToZeroV1
-- name    : Kyprianou.Ch08.StageB.occupationDiscountSupTendsToZeroV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:58:37.517798+00:00
-- url     : https://prove2.me/theorems/3e88ea67-034d-5bf0-a5df-d9d83b3990a7
-- title:
--   Zero discount is the increasing limit of positive-discount occupation integrals
-- statement:
--   For a nonnegative measurable occupation integrand, its zero-discount integral is the supremum of its discounted integrals at rates 1/(n+1), including when the limit is infinite.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.occupationDiscountSupTendsToZeroV1 {T : Type} [MeasurableSpace T] (μ : Measure T)
    (t : T → ℝ) (ht : Measurable t) (ht0 : ∀ u, 0 ≤ t u)
    (f : T → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ u, f u ∂μ) = ⨆ n : ℕ, ∫⁻ u, ENNReal.ofReal
      (Real.exp (-(1 / (((n+1 : ℕ) : ℝ))) * t u)) * f u ∂μ := by sorry
