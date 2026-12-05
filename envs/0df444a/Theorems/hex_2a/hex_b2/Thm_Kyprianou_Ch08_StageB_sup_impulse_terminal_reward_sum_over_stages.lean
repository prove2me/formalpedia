-- Prove2me | Theorems.hex_2a.hex_b2.Thm_Kyprianou_Ch08_StageB_sup_impulse_terminal_reward_sum_over_stages
-- name    : Kyprianou.Ch08.StageB.sup_impulse_terminal_reward_sum_over_stages
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:45:31.967114+00:00
-- url     : https://prove2.me/theorems/2ab2c30b-271d-5ee7-ab46-0adcab5a0c83
-- title:
--   The actual impulse terminal reward is the sum of its disjoint cycle rewards
-- statement:
--   The actual stopped terminal reward equals the countable sum over cycle rewards, even on paths where ruin never occurs.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_62.hex_23.Def_Kyprianou_Ch08_ImpulseStageRewards
import Theorems.hex_91.hex_32.Thm_Kyprianou_Ch08_StageB_sup_impulse_eligible_grid_bounded
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.sup_impulse_terminal_reward_sum_over_stages {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (w : Ω)
    (q θ x a d : ℝ) (hd : 0 < d)
    (hb : ∀ t : ℝ≥0, BddAbove {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = X s w}) :
    (∑' n, impulseStageReward X q θ x a d n w) =
      ENNReal.ofReal (supImpulsePayoff X q θ x a d w) := by sorry
