-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.endpoint_discount_partition_total
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T15:08:54.871218+00:00
-- url     : https://prove2.me/submissions/dd767dd7-dff0-430b-947c-8c2ed313b74a

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false

theorem solution (μ : Measure ℝ) (F : ℝ → ℝ≥0∞) (u : ℕ → ℝ) (hu : Monotone u)
    (n : ℕ) :
    (∫⁻ t in Ioc (u 0) (u n), F t ∂μ) =
      ∑ i ∈ Finset.range n, ∫⁻ t in Ioc (u i) (u (i+1)), F t ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, ← lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl),
      Set.Ioc_union_Ioc_eq_Ioc (hu (Nat.zero_le n)) (hu (Nat.le_succ n))]

