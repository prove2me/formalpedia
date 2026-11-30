-- Prove2me | Theorems.hex_2b.hex_41.Thm_MLAMaxDelay_RandomizedTimer_rc_schedule_lower
-- name    : MLAMaxDelay.RandomizedTimer.rc_schedule_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:44:22.326131+00:00
-- url     : https://prove2.me/theorems/2b410d88-e3bd-5759-9cff-1ceb186223f1
-- title:
--   A feasible schedule costs at least the ideal cost of its batch partition
-- statement:
--   Let $S$ be a feasible service schedule for an input $I$. Then the nonempty batches actually cleared by the services of $S$ form a partition $\Pi$ of the request occurrences of $I$, and
--
--   $$\sum_{B\in\Pi}\varphi(B)\le\mathrm{cost}(S),\qquad \varphi(B)=\kappa(B)+\beta(B)-\alpha(B).$$
--
--   This is the first half of the proof of Proposition 3.1: a service at time $t$ clearing $B$ has $t\ge\beta(B)$ and its subtree weighs at least $\kappa(B)$.
-- source:
--   Lu, Ren, Liu, Tang, Online Multi-Level Aggregation with Maximum Delay, STOC 2027 submission #217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/217.pdf, proof of Proposition 3.1, p. 6

import Definitions.hex_0a.hex_3f.Def_MLAMaxDelay_RandomizedTimer_Model

namespace MLAMaxDelay.RandomizedTimer

theorem rc_schedule_lower {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (I : Input V) (S : Schedule V)
    (hS : Feasible T I S) :
    ∃ P : Finset (Finset ℕ), IsPartition I P ∧ ∑ B ∈ P, idealCost T I B ≤ rawCost T I S := by sorry

end MLAMaxDelay.RandomizedTimer
