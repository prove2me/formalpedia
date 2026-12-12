-- Prove2me | Theorems.hex_11.hex_a4.Thm_MindUploadOpen_RankRecall_coupled_rank_impossibility_conjecture
-- name    : MindUploadOpen.RankRecall.coupled_rank_impossibility_conjecture
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T19:26:46.450391+00:00
-- url     : https://prove2.me/theorems/11a409c4-750e-52a1-90d0-5674b875b869
-- title:
--   Unresolved part of Conjecture 1 — Low-rank capacity upper bound for the coupled model
-- statement:
--   Assume $1\le p$ and $1\le m\le d$ in each term. Let $0<\kappa<1$ and $\alpha>0$, and consider arbitrary sequences with $d,p,m\to\infty$, $m/d\to\kappa$, and $p\log p/d^2\to\alpha$. If $\alpha$ is larger than the capacity function defined from the quarter-circle distribution, the probability that a matrix of rank at most $m$ exactly recalls all items in the coupled model, where targets are shared across all queries, tends to $0$. This is the conjecture that, together with the known achievability, resolves the unresolved part of capacity equivalence.
-- source:
--   Giorlandino et al., Factual recall in linear associative memories: sharp asymptotics and mechanistic insights, arXiv:2605.10795v2 (4 Nov 2026), Section 2 equations (1)-(3), Conjecture 1; Section 5.3 equation (9), Theorem 1 and Remark 1; Section 6. https://arxiv.org/html/2605.10795v2 Conjecture 1 restricted to 0<κ<1 and its remaining impossibility direction, explicitly open in Remark 1 and Section 6. No claim of openness for κ=1.

import Definitions.hex_1b.hex_80.Def_MOP_RankRecall

namespace MindUploadOpen.RankRecall
open Filter
theorem coupled_rank_impossibility_conjecture (κ α : ℝ) (d p m : ℕ → ℕ)
    (hκpos : 0 < κ) (hκone : κ < 1) (hsize : ∀ k : ℕ, 1 ≤ p k ∧ 1 ≤ m k ∧ m k ≤ d k)
    (hαpos : 0 < α)
    (hd : Tendsto d atTop atTop) (hp : Tendsto p atTop atTop)
    (hm : Tendsto m atTop atTop)
    (hrank : Tendsto (fun k => (m k : ℝ) / (d k : ℝ)) atTop (nhds κ))
    (hload : Tendsto (fun k => loadRatio (p k) (d k)) atTop (nhds α))
    (habove : criticalCapacity κ < α) :
    Tendsto (fun k => coupledProbability (p k) (d k) (m k)) atTop (nhds 0) := by sorry
end MindUploadOpen.RankRecall
