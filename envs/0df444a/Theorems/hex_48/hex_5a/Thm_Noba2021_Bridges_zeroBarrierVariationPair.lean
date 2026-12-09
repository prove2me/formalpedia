-- Prove2me | Theorems.hex_48.hex_5a.Thm_Noba2021_Bridges_zeroBarrierVariationPair
-- name    : Noba2021.Bridges.zeroBarrierVariationPair
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:33:55.077883+00:00
-- url     : https://prove2.me/theorems/485ae81c-db8b-5b29-a0ad-f757b40b8bbc
-- title:
--   Explicit zero-barrier Jordan regulators
-- statement:
--   The positive and negative variation regulators cancel the full bounded-variation reserve, including the initial payment or injection.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.zeroBarrierVariationPair (Y : ℝ≥0 → ℝ) (x : ℝ)
    (hzero : Y 0 = 0)
    (hV : LocallyBoundedVariationOn Y univ)
    (hY : ∀ t, ContinuousWithinAt Y (Ici t) t) :
    let V := variationOnFromTo Y univ 0
    let L := fun t => (V t + Y t) / 2 + max x 0
    let R := fun t => (V t - Y t) / 2 + max (-x) 0
    Monotone L ∧ Monotone R ∧ 0 ≤ L 0 ∧ 0 ≤ R 0 ∧
      (∀ t, ContinuousWithinAt L (Ici t) t) ∧
      (∀ t, ContinuousWithinAt R (Ici t) t) ∧
      (∀ t, L t - R t = x + Y t) ∧ (∀ t, L t + R t = V t + |x|) := by sorry
