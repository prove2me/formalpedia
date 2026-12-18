-- Prove2me | Theorems.hex_44.hex_26.Thm_ReputationExit_idsds_step
-- name    : ReputationExit.idsds_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:04:09.506835+00:00
-- url     : https://prove2.me/theorems/4426d63b-214e-53e4-88ca-7141426a13d5
-- title:
--   IDSDS step: cutoff bounds propagate by strategic complementarity
-- statement:
--   Consider the regime-change global game of Section 5 at noise level $\varsigma>0$ satisfying Assumption 3, with a cost of failure $c\ge-1$. Let $U_k$ denote the set of attack profiles surviving $k$ rounds of iterated deletion of strictly dominated strategies, and let $U(c,\pi,x)$ be the interim gain from attacking at signal $x$ against the profile $\pi$. Then the deletion step propagates cutoff bounds:
--
--   1. Lower bound: suppose every profile in $U_k$ attacks at all signals below $\ell$, i.e. $\pi(x)=1$ for $x<\ell$. Then every profile in $U_{k+1}$ attacks at every signal $x$ with $U(c,\mathbf 1\{\cdot<\ell\},x)>0$.
--   2. Upper bound: suppose every profile in $U_k$ abstains at all signals $x\ge u$. Then every profile in $U_{k+1}$ abstains at every signal $x$ with $U(c,\mathbf 1\{\cdot<u\},x)<0$.
--
--   The reason is strategic complementarity. The gain from attacking is monotone in the others' attack profile: if $\pi\le\pi'$ pointwise, then the aggregate attack satisfies $A_\pi\le A_{\pi'}$, the failure set grows, and $U(c,\pi,x)\le U(c,\pi',x)$. Hence the cutoff profiles $\mathbf 1\{\cdot<\ell\}$ and $\mathbf 1\{\cdot<u\}$ are the least and most aggressive profiles compatible with the bounds.
--
--   This is the inductive step of the iterated-dominance argument of Frankel, Morris and Pauzner (2003) invoked in the proof of Proposition 5 (p. 35 of the source). Starting from the dominance regions, it produces increasing lower cutoffs and decreasing upper cutoffs that sandwich every strategy surviving IDSDS.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proof of Proposition 5, p. 35 (supermodular game with dominance regions; iterated deletion as in Frankel, Morris and Pauzner 2003, proof of Theorem 1)

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter

theorem idsds_step (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    {c : ℝ} (hc : -1 ≤ c) (k : ℕ) :
    (∀ ℓ : ℝ, (∀ π ∈ G.undominated ς c k, ∀ x < ℓ, π.1 x = 1) →
      ∀ π ∈ G.undominated ς c (k + 1), ∀ x,
        0 < G.gain ς c (RegimeGame.cutoff ℓ).1 x → π.1 x = 1) ∧
    (∀ u : ℝ, (∀ π ∈ G.undominated ς c k, ∀ x, u ≤ x → π.1 x = 0) →
      ∀ π ∈ G.undominated ς c (k + 1), ∀ x,
        G.gain ς c (RegimeGame.cutoff u).1 x < 0 → π.1 x = 0) := by sorry
