-- Prove2me | Theorems.hex_36.hex_5c.Thm_SennottDP_BOR_optimal_stationary_recurrence
-- name    : SennottDP.BOR.optimal_stationary_recurrence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T08:39:04.028979+00:00
-- url     : https://prove2.me/theorems/365c0b8a-879a-5675-9d61-dee7018e8517
-- title:
--   Optimal stationary policies have positive recurrent states of low cost and no null recurrent classes
-- statement:
--   Assume that the minimum average cost is a finite constant $J\ge0$, i.e. $J(i)=J$ for all $i$, let $\varepsilon>0$, and let $e$ be an average cost optimal stationary policy such that
--   $$D(e)=\{i : C(i,e)\le J+\varepsilon\}$$
--   is finite. Then, for the Markov chain induced by $e$:
--
--   1. some state of $D(e)$ is positive recurrent;
--   2. any set of pairwise non-communicating positive recurrent states has at most $|D(e)|$ elements (so there are at most $|D(e)|$ positive recurrent classes);
--   3. every recurrent state is positive recurrent (there is no null recurrent class).
--
--   This is part (ii) of Theorem 7.5.6 of Sennott (1999), p. 145, isolated from the (BOR) assumptions: under (BOR) the finiteness of $D(e)$ follows from $J\le J_d$ and (BOR2). The state $i_0$ in the formal statement only records that the state space is nonempty.
--
--   **Formalization Note** $|D(e)|$ is `Set.encard`, which is $\infty$ for infinite sets; the number of classes is expressed through finite sets of pairwise non-communicating positive recurrent states.
-- source:
--   Sennott, Stochastic Dynamic Programming and the Control of Queueing Systems (Wiley, 1999), Theorem 7.5.6(ii), p. 145

import Mathlib
import Definitions.hex_56.hex_9f.Def_SennottDP_BOR_Assumptions

open scoped ENNReal NNReal
open Filter Topology

namespace SennottDP.BOR

/-- Sennott (1999), Theorem 7.5.6(ii), p. 145, isolated: let the minimum average cost be the
constant `J`, `ε > 0`, and `e` an average cost optimal stationary policy whose set
`D(e) = {i | C(i,e) ≤ J + ε}` is finite. Then `e` has a positive recurrent state in `D(e)`, a set
of pairwise non-communicating positive recurrent states has at most `|D(e)|` elements, and every
recurrent state is positive recurrent. -/
theorem optimal_stationary_recurrence {S Act : Type} [Countable S]
    (M : SennottDP.Discounted.MDC S Act) (J : ℝ) (hJ : ∀ i, avgValue M i = ENNReal.ofReal J)
    (ε : ℝ) (hε : 0 < ε) (e : StationaryPolicy M) (he : IsAvgOptimal e.toPolicy)
    (hfin : (lowCostSetOf M e (ENNReal.ofReal J + ENNReal.ofReal ε)).Finite) (i0 : S) :
    (∃ j ∈ lowCostSetOf M e (ENNReal.ofReal J + ENNReal.ofReal ε), PosRecurrent e.toPolicy j) ∧
    (∀ F : Finset S, (∀ j ∈ F, PosRecurrent e.toPolicy j) →
      (∀ j ∈ F, ∀ k ∈ F, j ≠ k → ¬ Communicate e.toPolicy j k) →
      ((F.card : ℕ) : ℕ∞) ≤ (lowCostSetOf M e (ENNReal.ofReal J + ENNReal.ofReal ε)).encard) ∧
    (∀ j, Recurrent e.toPolicy j → PosRecurrent e.toPolicy j) := by sorry

end SennottDP.BOR
