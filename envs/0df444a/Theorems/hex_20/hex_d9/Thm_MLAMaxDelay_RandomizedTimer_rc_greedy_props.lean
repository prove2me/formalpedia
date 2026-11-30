-- Prove2me | Theorems.hex_20.hex_d9.Thm_MLAMaxDelay_RandomizedTimer_rc_greedy_props
-- name    : MLAMaxDelay.RandomizedTimer.rc_greedy_props
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:46:21.453138+00:00
-- url     : https://prove2.me/theorems/20d91aab-2b55-5f87-a1ba-a1614b60a2d1
-- title:
--   The $\theta$-greedy partition is weakly $\theta$-greedy with strict cuts
-- statement:
--   For every input $I$ with $n$ epochs and every real parameter $\theta$, the $\theta$-greedy partition $P_\theta$ of $[0,n)$ (take the longest $\theta$-connected prefix and repeat on the remaining suffix) is a partition of $[0,n)$ into consecutive nonempty blocks, each block is $\theta$-connected, and every nonfinal boundary $k$ of a block starting at $i$ satisfies the strict rejection condition
--
--   $$a_k-a_i>h_\theta(i,k-1),\qquad h_\theta=D-(1-\theta)C.$$
--
--   In particular $P_\theta$ is weakly $\theta$-greedy.
--
--   **Formalization Note** Epoch intervals are zero-based and half-open: the block $[p,q)$ consists of the epochs $p,\dots,q-1$, and its cost is $C(p,q)+a_{q-1}-a_p$ with $a_i$ = `epochTime I i`.
-- source:
--   Lu, Ren, Liu, Tang, Online Multi-Level Aggregation with Maximum Delay, STOC 2027 submission #217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/217.pdf, Section 4.2, definition of the $\theta$-greedy partition and eq. (7), p. 11

import Definitions.hex_08.hex_b0.Def_MLAMaxDelay_RandomizedTimer_Potential

namespace MLAMaxDelay.RandomizedTimer

theorem rc_greedy_props {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (I : Input V) (θ : ℝ) :
    WeaklyGreedy T I θ 0 (epochs I).length (greedyPartition T I θ) ∧
    StrictCuts T I θ (greedyPartition T I θ) := by sorry

end MLAMaxDelay.RandomizedTimer
