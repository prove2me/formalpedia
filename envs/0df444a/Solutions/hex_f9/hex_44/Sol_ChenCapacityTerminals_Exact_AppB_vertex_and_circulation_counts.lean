-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.AppB.vertex_and_circulation_counts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:56:55.041132+00:00
-- url     : https://prove2.me/submissions/0db21572-e816-41d4-9932-48d5fd2e71f8

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

set_option autoImplicit false

open Finset in
theorem solution (d h k : ℕ) (hd : 3 ≤ d) (w : ℕ → ℕ) (hw : ∀ i, w i ≤ d) :
    -- one copy: the base triple C₀ with its d - 3 leaves, and for each block i its w_i vertices,
    -- its bridge o_i, its d - w_i leaves and the 10 d leaves of the bridge
    (3 + (d - 3)) + ((range h).sum fun i => w i + 1 + (d - w i) + 10 * d) = d + h * (11 * d + 1) ∧
    -- with the root and 4d + 1 guards, the k copies give N = 4d + 2 + k [d + h (11 d + 1)]
    1 + (4 * d + 1) + k * ((3 + (d - 3)) + ((range h).sum fun i => w i + 1 + (d - w i) + 10 * d)) =
      4 * d + 2 + k * (d + h * (11 * d + 1)) ∧
    -- each of the 10 d leaves of every bridge sends one unit to its next 32 neighbours
    k * ((range h).sum fun _ => 10 * d * 32) = 320 * k * h * d := by
  have hblock : ∀ i, w i + 1 + (d - w i) + 10 * d = 11 * d + 1 := by
    intro i; have := hw i; omega
  have hsum : ((range h).sum fun i => w i + 1 + (d - w i) + 10 * d) = h * (11 * d + 1) := by
    rw [sum_congr rfl fun i _ => hblock i, sum_const, card_range, smul_eq_mul]
  have hbase : 3 + (d - 3) = d := by omega
  refine ⟨by rw [hsum, hbase], by rw [hsum, hbase]; ring, ?_⟩
  rw [sum_const, card_range, smul_eq_mul]
  ring
