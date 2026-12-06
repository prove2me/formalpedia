-- Prove2me | Theorems.hex_00.hex_7b.Thm_PvsNP_independent_schedule_replay_at_local_ranks
-- name    : PvsNP.independent_schedule_replay_at_local_ranks
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T17:38:20.63555+00:00
-- url     : https://prove2.me/theorems/007b65b4-9c17-5a9d-9f6a-0602e348701e
-- title:
--   Independent interleavings replay at local event counts
-- statement:
--   A schedule chooses one component per step. The selected component updates only its own state and emits an element of a commutative monoid. After any schedule, each component has the same state as in isolated replay for its occurrence count, and the global observation is the product of the local observations.
-- source:
--   Direct induction for shuffle replay and commutative observations.

import Mathlib

open scoped BigOperators

theorem PvsNP.independent_schedule_replay_at_local_ranks {Port State M : Type} [DecidableEq Port] [Fintype Port] [CommMonoid M]
    (step : Port → State → State × M) (schedule : List Port)
    (initial : Port → State × M) :
    let localStep := fun (i : Port) (s : State × M) =>
      ((step i s.1).1, s.2 * (step i s.1).2)
    let global := fun (s : (Port → State) × M) (i : Port) =>
      (Function.update s.1 i (step i (s.1 i)).1, s.2 * (step i (s.1 i)).2)
    schedule.foldl global (fun i => (initial i).1, ∏ i, (initial i).2) =
      (fun i => ((localStep i)^[schedule.count i] (initial i)).1,
        ∏ i, ((localStep i)^[schedule.count i] (initial i)).2) := by sorry
