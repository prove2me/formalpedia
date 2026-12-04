-- Prove2me | Theorems.hex_1a.hex_8c.Thm_OnlineListLabeling_proposition28_sparseReduction
-- name    : OnlineListLabeling.proposition28_sparseReduction
-- status  : Open
-- author  : @ajhconway
-- created : 2026-12-03T19:41:14.494289+00:00
-- url     : https://prove2.me/theorems/1a8cfbdb-64ae-5bd4-a935-8fdefd023f6c
-- title:
--   Proposition 28 — reduction from sparse to linear space
-- statement:
--   Let $T$ be nonnegative and convex on $[0,\infty)$, satisfy $T(0)=0$, and remain equivalent up to constant factors under scaling a sufficiently large argument by a constant factor. If 2-sparse list labeling admits expected amortized cost at most $T(\log N)$, then for $16\le\tau\le N^{o(1)}$, $\tau$-sparse list labeling admits cost $O(T(\log N/\log\tau)\log\tau)$. Here $N$ is the fixed occupancy ceiling.
--
--   For every fixed pair $0<a\le b$, there are positive comparison constants and a threshold $x_0>0$ such that $T(y)$ is within those factors of $T(x)$ whenever $x\ge x_0$ and $ax\le y\le bx$.
-- source:
--   Bender et al., arXiv:2203.02763v3, p. 21, Proposition 28. https://arxiv.org/pdf/2203.02763v3#page=22

import Definitions.hex_46.hex_bf.Def_OnlineListLabeling_OnlineCost

namespace OnlineListLabeling

theorem proposition28_sparseReduction (T : ℝ → ℝ) (hT : NonnegativeConvex T)
    (hscale : EventuallyStableScaling T) (hzero : T 0 = 0)
    (linear : SparseBound (fun _ => 2) (fun N => T (logCost N))) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℕ → ℝ, SparseRatio τ →
      SparseBound τ (fun N => C * sparseReductionCost T τ N) := by sorry

end OnlineListLabeling
