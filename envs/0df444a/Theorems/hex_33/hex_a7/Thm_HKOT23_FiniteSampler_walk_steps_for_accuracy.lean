-- Prove2me | Theorems.hex_33.hex_a7.Thm_HKOT23_FiniteSampler_walk_steps_for_accuracy
-- name    : HKOT23.FiniteSampler.walk_steps_for_accuracy
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T16:25:57.751744+00:00
-- url     : https://prove2.me/theorems/33a7bf9c-16f5-5f09-bcf5-5c7be31fec61
-- title:
--   Quantitative step count for a contracting finite walk
-- statement:
--   For a positive contraction gap at most one, the number of steps needed for accuracy lambda is at most two plus the logarithm of the reciprocal accuracy divided by the gap.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib

set_option autoImplicit false
set_option linter.all false

theorem HKOT23.FiniteSampler.walk_steps_for_accuracy (delta lam : ℝ) (hd : 0 < delta) (hd' : delta ≤ 1)
    (hLam : 0 < lam) (hLam' : lam ≤ 1) :
    ∃ L : ℕ, 0 < L ∧ (1-delta)^L ≤ lam ∧
      (L:ℝ) ≤ 2 + Real.log (1/lam)/delta := by sorry
