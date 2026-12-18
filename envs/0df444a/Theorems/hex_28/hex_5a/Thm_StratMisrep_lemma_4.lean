-- Prove2me | Theorems.hex_28.hex_5a.Thm_StratMisrep_lemma_4
-- name    : StratMisrep.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:17.21048+00:00
-- url     : https://prove2.me/theorems/285a020c-b23e-5f2e-ba23-f4113252dd45
-- title:
--   Lemma 4 — with $k=1$ and Assumption 1, $Q_E=F^{n-1}$ is convex for all large $n$
-- statement:
--   Let $k = 1$. Under Assumption 1 there is a positive integer $N$ such that for every $n \ge N$ the efficient allocation rule $Q_E = F^{n-1}$ of the $n$-agent model is convex on $\Theta$.
--
--   Differences from the source:
--   - encoding: Assumption 1: f(θ) ∈ [β̲₁, β̄₁] and f′(θ) ≥ −β₂ on [θ̲, θ̄] → Assumption1 D β̲₁ β̄₁ β₂: positive constants, the density bounds at every θ ∈ Θ, and a derivative of f within Θ at every θ ∈ Θ that is ≥ −β₂; reason: the derivative of f on the closed interval is one-sided at the endpoints
-- source:
--   Li, Qiu, Allocating Resources under Strategic Misrepresentation, arXiv:2603.04173v1, Lemma 4, p. 14

import Mathlib
import Definitions.hex_62.hex_26.Def_StratMisrep_QE
import Definitions.hex_5f.hex_d5.Def_StratMisrep_Assumption1

namespace StratMisrep

/-- **Lemma 4** (arXiv:2603.04173v1, Lemma 4, p. 14). Let `k = 1`. Under Assumption 1 there is a
positive integer `N` such that for every `n ≥ N` the efficient allocation rule
`Q_E = F^{n−1}` (with `n` agents) is convex on `Θ`. -/
theorem lemma_4 (D : CHMSPricing.SpmMatroid.ValueDist) (b1lo b1hi b2 : ℝ) (hA : Assumption1 D b1lo b1hi b2) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ConvexOn ℝ (Set.Icc D.lo D.hi) (QE D n 1) := by sorry

end StratMisrep
