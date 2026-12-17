-- Prove2me | Theorems.hex_46.hex_ee.Thm_SubmodGAPRandOrder_lemma_3_3
-- name    : SubmodGAPRandOrder.lemma_3_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:56:54.076653+00:00
-- url     : https://prove2.me/theorems/46ee667b-fe53-5319-ab1c-d550ec8305d6
-- title:
--   Lemma 3.3 — a tentative load exceeds the budget with probability ≤ Σ_{k=t+1}^{ℓ−1} 1/k given Q_{ℓ−1}
-- statement:
--   Run Algorithm 1 with sampling length $t$ and a fractional $\beta$-approximate subroutine. Let $\ell\in\{t+1,\dots,n\}$ and let $Q_{\ell-1}\subset[n]$ with $|Q_{\ell-1}|=\ell-1$ be arbitrary. Conditioned on the items revealed in the first $\ell-1$ rounds being $Q_{\ell-1}$ (so that $\pi(\ell-1),\dots,\pi(t+1)$ are drawn backwards uniformly from $Q_{\ell-1},Q_{\ell-2},\dots$, and the agents of rounds $t+1,\dots,\ell-1$ are drawn by the algorithm), for every agent $j$
--   $$\mathbb P\Big[\sum_{k=t+1}^{\ell-1}c_{\pi(k),j}\,y^{(k)}_{\pi(k),j}>B_j\ \Big|\ Q_{\ell-1}\Big]\le\sum_{k=t+1}^{\ell-1}\frac1k.$$
--
--   Differences from the source:
--   - encoding: assignments x ∈ {0,1}^{n×m}, items [n], agents [m] → sets of pairs Finset (Fin n × Fin m); items Fin n, agents Fin m; round ℓ is the 0-based index ℓ − 1 of π; reason: Lean convention; same instances
--   - reading: costs c_{i,j} (sign not stated) → 0 ≤ c_{i,j} in every instance (with B_j > 0 and c_{i,j} ≤ B_j); reason: the paper calls them costs and applies Markov's inequality to sums of them (proof of Lemma 3.3, p. 9); excluded case: negative costs
--   - reading: β, "the approximation" (range not stated) → 0 ≤ β ≤ 1; reason: β is the approximation ratio of a maximization subroutine; α = β(…) must lie in [0, 1] (p. 7)
--   - generalization: F(x̃(Q_ℓ)) ≥ β f(x*(Q_ℓ)) for the computed x̃ (p. 7) → E_x̃[F(x̃(Q))] ≥ β f(x*(Q)) over the subroutine's randomness, for every Q; reason: the proofs use only the expectation (pp. 9–11); the pointwise guarantee implies it, so the paper's subroutines are covered
--   - encoding: "potentially randomized computation" of x̃(Q_ℓ) using only the revealed items Q_ℓ → the law of x̃(Q) is a probability mass function depending only on the set Q and on the instance restricted to Q (IsLocal); reason: a randomized computation draws countably many outcomes; locality is the online-information clause of p. 7
--   - generalization: sampling length ⌊n/√e⌋ of Algorithm 1 → any sampling length t ∈ ℕ; reason: the analysis treats the last sampling round t as a parameter (p. 7); t = ⌊n/√e⌋ is an instance
--   - encoding: P[A | Q_{ℓ−1}] for a fixed (ℓ−1)-set Q_{ℓ−1} → P[A ∧ Q_{ℓ−1} = Q] compared with (bound) · P[Q_{ℓ−1} = Q]; reason: same statement; the conditioning event has positive probability
-- source:
--   Klimm and Knaack, Submodular Welfare Maximization with Budget Constraints in the Random-Order Model, arXiv:2606.22520v1, Lemma 3.3, pp. 8–9

import Mathlib
import Definitions.hex_34.hex_2b.Def_SubmodGAPRandOrder_Instance
import Definitions.hex_c2.hex_5e.Def_SubmodGAPRandOrder_RandomOrder
import Definitions.hex_58.hex_49.Def_SubmodGAPRandOrder_Subroutine
import Definitions.hex_62.hex_a8.Def_SubmodGAPRandOrder_Algorithms

namespace SubmodGAPRandOrder

/-- **Lemma 3.3** (Klimm and Knaack, Submodular Welfare Maximization with Budget Constraints in the Random-Order Model, arXiv:2606.22520v1, Lemma 3.3, pp. 8–9). Run Algorithm 1 with sampling length `t` and a
fractional `β`-approximate subroutine. Let `ℓ ∈ {t+1, …, n}` and let `Q_{ℓ−1} ⊂ [n]` with
`|Q_{ℓ−1}| = ℓ − 1`. Conditioned on the items revealed in the first `ℓ − 1` rounds being
`Q_{ℓ−1}`, for every agent `j` the tentative load
`∑_{k=t+1}^{ℓ−1} c_{π(k),j} y(k)_{π(k),j}` exceeds `B_j` with probability at most
`∑_{k=t+1}^{ℓ−1} 1/k`.

**Formalization Note.** Probabilities are over the law `gapRunDist I sub t` of a run (uniform
arrival order, the agent draws of all rounds and the subroutine's randomness; the coin of
Algorithm 2 is also drawn and is irrelevant here). The conditional statement
`P[A | Q_{ℓ−1}] ≤ s` is written `P[A ∩ {Q_{ℓ−1} = Q}] ≤ s · P[Q_{ℓ−1} = Q]` (the event has positive
probability since `|Q| = ℓ − 1 ≤ n`). The paper's description of the conditional law (backward
sampling of `π(ℓ−1), …, π(t+1)` from `Q_{ℓ−1}`, agents drawn in rounds `t+1, …, ℓ−1`) is exactly
this conditional law of the run. `tentLoad … j (ℓ − 1)` sums over rounds `1, …, ℓ−1`; rounds `≤ t`
have no tentative assignment. The sampling length `t` is arbitrary (the paper's analysis
parameter, p. 7). The subroutine
`sub` is a fractional `β`-approximate assignment subroutine (`IsApproxSubroutine`: local, feasible
for (2) on the revealed set, `E[F(x̃(Q))] ≥ β f(x*(Q))`), `0 ≤ β ≤ 1`. -/
theorem lemma_3_3 {n m : ℕ} (I : Instance n m) (sub : Subroutine n m) (β : ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hsub : IsApproxSubroutine sub β) (t ℓ : ℕ)
    (hℓ : t + 1 ≤ ℓ ∧ ℓ ≤ n) (Q : Finset (Fin n)) (hQ : Q.card = ℓ - 1) (j : Fin m) :
    prob (gapRunDist I sub t)
        (fun r => I.B j < tentLoad I t r.1 r.2.2 j (ℓ - 1) ∧ revealed r.1 (ℓ - 1) = Q) ≤
      (∑ k ∈ Finset.Ico (t + 1) ℓ, (1 : ℝ) / k) *
        prob (gapRunDist I sub t) (fun r => revealed r.1 (ℓ - 1) = Q) := by sorry

end SubmodGAPRandOrder
