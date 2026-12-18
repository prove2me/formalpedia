-- Prove2me | Theorems.hex_48.hex_55.Thm_SubmodGAPRandOrder_lemma_A_1
-- name    : SubmodGAPRandOrder.lemma_A_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:58:59.432167+00:00
-- url     : https://prove2.me/theorems/4855dfe1-e58c-5bfd-a82f-e713c5445333
-- title:
--   Lemma A.1 — inequality (5) for SubMatching, under the standing assumption t ≥ n/2 of the proof of Theorem 4.1
-- statement:
--   Run Algorithm 3 with a sampling length $t\ge n/2$ and a fractional $\beta$-approximate matching subroutine. Then
--   $$\sum_{\ell=t+1}^{n}\frac t{\ell-1}\,\mathbb E\big[f(e^{(\ell)}\mid E^{(\ell+)})\big]\ge\beta\,\frac tn\sum_{\ell=t+1}^{n}\frac1{\ell-1}\Big(1-\sum_{k=t+1}^{\ell-1}\frac1{k-1}\Big)f(M^*),$$
--   where $\{e^{(\ell)}\}$ is the tentative edge of round $\ell$ (empty if no vertex is drawn) and $E^{(\ell+)}$ the set of tentative edges of rounds $\ell+1,\dots,n$.
--
--   Differences from the source:
--   - encoding: f : 2^E → ℝ normalized monotone submodular on the edge set → f on all sets of pairs U × V, normalized monotone submodular; matchings and fractional matchings use only edges of E; reason: every such f on 2^E extends by S ↦ f(S ∩ E); only values on edge sets are used
--   - reading: β, "the approximation" (range not stated) → 0 ≤ β ≤ 1; reason: β is the approximation ratio of a maximization subroutine; α = β(…) must lie in [0, 1] (p. 7)
--   - generalization: F(x̃(Q_ℓ)) ≥ β f(x*(Q_ℓ)) for the computed x̃ (p. 7) → E_x̃[F(x̃(Q))] ≥ β f(x*(Q)) over the subroutine's randomness, for every Q; reason: the proofs use only the expectation (pp. 9–11); the pointwise guarantee implies it, so the paper's subroutines are covered
--   - encoding: "potentially randomized computation" of x̃(Q_ℓ) using only the revealed items Q_ℓ → the law of x̃(Q) is a probability mass function depending only on the set Q and on the instance restricted to Q (IsLocal); reason: a randomized computation draws countably many outcomes; locality is the online-information clause of p. 7
--   - generalization: sampling length ⌊n/e^{2−√2}⌋ of Algorithm 3 → any sampling length t ∈ ℕ; reason: the analysis treats t as a parameter (p. 15); t = ⌊n/e^{2−√2}⌋ is an instance
--   - reading: the lemma's sentence restates no hypothesis on t → n ≤ 2t (t ≥ n/2); reason: Appendix A is headed "Deferred Parts from the Proof of Theorem 4.1" (p. 18), that proof begins "Let t ≥ n/2" (p. 16), and the lemma's own proof uses "for every t ≥ n/2" (p. 18), so t ≥ n/2 is the standing assumption of the lemma's context; for the printed t = ⌊n/e^{2−√2}⌋ it fails only at n ∈ {1, 3, 5, 7}, which Theorem 4.1 absorbs in its o(1)
-- source:
--   Klimm and Knaack, Submodular Welfare Maximization with Budget Constraints in the Random-Order Model, arXiv:2606.22520v1, Lemma A.1, p. 18

import Mathlib
import Definitions.hex_34.hex_2b.Def_SubmodGAPRandOrder_Instance
import Definitions.hex_c2.hex_5e.Def_SubmodGAPRandOrder_RandomOrder
import Definitions.hex_62.hex_a8.Def_SubmodGAPRandOrder_Algorithms
import Definitions.hex_b2.hex_af.Def_SubmodGAPRandOrder_Matching

namespace SubmodGAPRandOrder

/-- **Lemma A.1** (Klimm and Knaack, Submodular Welfare Maximization with Budget Constraints in the Random-Order Model, arXiv:2606.22520v1, Lemma A.1, p. 18; stated under `t ≥ n/2`, the standing assumption of the proof of Theorem 4.1, p. 16, whose deferred part Appendix A is).
Run Algorithm 3 with sampling length `t ≥ n/2` and a fractional `β`-approximate matching subroutine.
Then
`∑_{ℓ=t+1}^{n} (t/(ℓ−1)) E[f(e(ℓ) | E(ℓ+))] ≥ β (t/n) ∑_{ℓ=t+1}^{n} (1/(ℓ−1)) (1 − ∑_{k=t+1}^{ℓ−1} 1/(k−1)) f(M*)`.

**Formalization Note.** `{e(ℓ)}` (or `∅` if no vertex is drawn) is `yAt t π v ℓ` and
`E(ℓ+) = yAfter t π v ℓ`, the tentative edges of rounds `ℓ+1, …, n`; `f(A | B) = setMarginal f A B`.
The right-hand side is `β · fBound n t · f(M*)`. The lemma is the deferred part of the proof of
Theorem 4.1, which begins "Let `t ≥ n/2`" (p. 16), and its own proof uses
`∑_{k=t+1}^{h} 1/(k−1) ≤ 1` "for every `t ≥ n/2`" (p. 18): this standing assumption of the
context is the hypothesis `n ≤ 2t`. The
sampling length is otherwise arbitrary. Divisions are real (`ℓ − 1 ≥ t ≥ 1` whenever a sum is
nonempty and `n ≥ 1`). The subroutine `msub` is a fractional `β`-approximate matching
subroutine (`IsMatchApproxSubroutine`: local, a fractional matching on `Q ∪ V`,
`E[F(x̃(Q))] ≥ β f(M*(Q))`), `0 ≤ β ≤ 1`. -/
theorem lemma_A_1 {n p : ℕ} (G : MatchingInstance n p) (msub : MatchSubroutine n p) (β : ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hmsub : IsMatchApproxSubroutine msub β) (t : ℕ)
    (ht : n ≤ 2 * t) :
    β * fBound n t * G.optMatch ≤
      ∑ ℓ ∈ Finset.Icc (t + 1) n, (t : ℝ) / ((ℓ : ℝ) - 1) *
        expect (matchRunDist G msub t)
          (fun r => setMarginal G.f (yAt t r.1 r.2.2 ℓ) (yAfter t r.1 r.2.2 ℓ)) := by sorry

end SubmodGAPRandOrder
