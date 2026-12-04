-- Prove2me | Theorems.hex_28.hex_71.Thm_Kyprianou_Ch07_discountedRewardsSplitAtFirstEntryV1
-- name    : Kyprianou.Ch07.discountedRewardsSplitAtFirstEntryV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:50:10.130067+00:00
-- url     : https://prove2.me/theorems/287119be-e46c-5176-bd82-2995e70311f1
-- title:
--   Discounted positive rewards split at first entrance
-- statement:
--   An arbitrary measurable nonnegative discounted reward sequence splits into the rewards before first entrance and the rewards grouped by first entrance time and by lag. No stopping-time finiteness assumption is required.
-- source:
--   Kyprianou (2006), Theorem 7.4; first-entry potential calculation.

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch07.discountedRewardsSplitAtFirstEntryV1 {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (A : ℕ → Set Ω) (hA : ∀ n, MeasurableSet (A n))
    (F : ℕ → Ω → ℝ≥0∞) (hF : ∀ n, Measurable (F n)) (r : ℝ≥0∞) :
    let E (k : ℕ) := A k \ ⋃ j : Fin k, A j
    let T (n : ℕ) := {ω : Ω | ∀ j ≤ n, ω ∉ A j}
    (∑' n, r^n * ∫⁻ ω, F n ω ∂P) =
      (∑' n, r^n * ∫⁻ ω in T n, F n ω ∂P) +
        ∑' k : ℕ, r^k * ∑' m : ℕ, r^m * ∫⁻ ω in E k, F (k+m) ω ∂P := by
  sorry
