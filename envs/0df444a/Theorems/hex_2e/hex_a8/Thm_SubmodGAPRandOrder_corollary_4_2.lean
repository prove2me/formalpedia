-- Prove2me | Theorems.hex_2e.hex_a8.Thm_SubmodGAPRandOrder_corollary_4_2
-- name    : SubmodGAPRandOrder.corollary_4_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:59:43.618705+00:00
-- url     : https://prove2.me/theorems/2ea86715-faa7-548f-8710-3a9dedd9c16a
-- title:
--   Corollary 4.2 — (1 − 1/e)(√2 − 1)e^{√2−2}- and (√2 − 1)e^{√2−2}-competitive matching algorithms
-- statement:
--   The submodular secretary matching problem in the random-order model admits
--   1. a (polynomial) $\alpha$-competitive randomized algorithm with $\alpha=(1-\frac1e)(\sqrt2-1)e^{\sqrt2-2}$: SubMatching run with any local subroutine that is a $(1-\frac1e)$-approximation for the fractional matching relaxation on the revealed vertices always outputs a matching and earns $\mathbb E[f(M)]\ge(\alpha-o(1))f(M^*)$; and
--   2. an $\alpha$-competitive randomized algorithm with $\alpha=(\sqrt2-1)e^{\sqrt2-2}$: there is a local subroutine with which SubMatching always outputs a matching and earns $\mathbb E[f(M)]\ge(\alpha-o(1))f(M^*)$.
--
--   Each $o(1)$ depends only on the number of online vertices.
--
--   Differences from the source:
--   - encoding: f : 2^E → ℝ normalized monotone submodular on the edge set → f on all sets of pairs U × V, normalized monotone submodular; matchings and fractional matchings use only edges of E; reason: every such f on 2^E extends by S ↦ f(S ∩ E); only values on edge sets are used
--   - reading: "a polynomial α-competitive randomized algorithm" with α = (1 − 1/e)·(…) → the algorithm run with any local subroutine that is a (1 − 1/e)-approximation for the relaxation on the revealed items achieves the ratio; the running time is not formalized; reason: the paper has no machine model; polynomial time rests on Lemma 2.2, quoted from [7] and excluded
--   - generalization: "an α-competitive randomized algorithm" exists → there is a local subroutine with which the paper's algorithm achieves the ratio; reason: that algorithm with a local subroutine is a random-order online algorithm, so the source's existence claim follows
--   - encoding: "potentially randomized computation" of x̃(Q_ℓ) using only the revealed items Q_ℓ → the law of x̃(Q) is a probability mass function depending only on the set Q and on the instance restricted to Q (IsLocal); reason: a randomized computation draws countably many outcomes; locality is the online-information clause of p. 7
--   - encoding: o(1), a term vanishing as n → ∞ → a function ε : ℕ → ℝ with ε(n) → 0, chosen before the number of agents, the instance, the subroutine and β; reason: the paper's o(1) depends on n only (p. 7)
--   - encoding: the computed matching is feasible (for every run) → for every run of positive probability; reason: a run of probability 0 is never executed
-- source:
--   Klimm and Knaack, Submodular Welfare Maximization with Budget Constraints in the Random-Order Model, arXiv:2606.22520v1, Corollary 4.2, pp. 14–15

import Mathlib
import Definitions.hex_34.hex_2b.Def_SubmodGAPRandOrder_Instance
import Definitions.hex_c2.hex_5e.Def_SubmodGAPRandOrder_RandomOrder
import Definitions.hex_62.hex_a8.Def_SubmodGAPRandOrder_Algorithms
import Definitions.hex_b2.hex_af.Def_SubmodGAPRandOrder_Matching
open Filter Topology

namespace SubmodGAPRandOrder

/-- **Corollary 4.2** (Klimm and Knaack, Submodular Welfare Maximization with Budget Constraints in the Random-Order Model, arXiv:2606.22520v1, Corollary 4.2, pp. 14–15). The submodular secretary matching problem
in the random-order model admits (1) a (polynomial) `α`-competitive randomized algorithm with
`α = (1 − 1/e)(√2 − 1)e^{√2−2}`, and (2) an `α`-competitive randomized algorithm with
`α = (√2 − 1)e^{√2−2}`.

**Formalization Note.** Clause (1): SubMatching run with any local subroutine that is a
`(1 − 1/e)`-approximation for the fractional matching relaxation on the revealed vertices
(`IsMatchRelaxApproxSubroutine`, the continuous greedy guarantee of Lemma 2.2) always outputs a
matching and `E[f(M)] ≥ ((1 − 1/e)(√2 − 1)e^{√2−2} − o(1)) f(M*)`. "Polynomial" is not formalized
(no machine model; it rests on the quoted Lemma 2.2). Clause (2): there is a local subroutine (for
every `n, p`) with which SubMatching always outputs a matching and
`E[f(M)] ≥ ((√2 − 1)e^{√2−2} − o(1)) f(M*)`. Each `o(1)` is a function `ε(n) → 0` of `n` only. -/
theorem corollary_4_2 :
    (∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ (n p : ℕ) (G : MatchingInstance n p) (msub : MatchSubroutine n p),
        IsMatchRelaxApproxSubroutine msub (1 - 1 / Real.exp 1) →
        (∀ r ∈ (matchRunDist G msub (matchThreshold n)).support,
          G.IsMatching (alg3Out (matchThreshold n) r)) ∧
        ((1 - 1 / Real.exp 1) * ((Real.sqrt 2 - 1) * Real.exp (Real.sqrt 2 - 2)) - ε n) *
            G.optMatch ≤
          expect (matchRunDist G msub (matchThreshold n))
            (fun r => G.f (alg3Out (matchThreshold n) r))) ∧
    (∃ msub : (n p : ℕ) → MatchSubroutine n p, (∀ n p, IsMatchLocal (msub n p)) ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
        ∀ (n p : ℕ) (G : MatchingInstance n p),
          (∀ r ∈ (matchRunDist G (msub n p) (matchThreshold n)).support,
            G.IsMatching (alg3Out (matchThreshold n) r)) ∧
          ((Real.sqrt 2 - 1) * Real.exp (Real.sqrt 2 - 2) - ε n) * G.optMatch ≤
            expect (matchRunDist G (msub n p) (matchThreshold n))
              (fun r => G.f (alg3Out (matchThreshold n) r))) := by sorry

end SubmodGAPRandOrder
