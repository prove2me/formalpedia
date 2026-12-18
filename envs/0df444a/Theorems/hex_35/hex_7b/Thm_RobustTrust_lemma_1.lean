-- Prove2me | Theorems.hex_35.hex_7b.Thm_RobustTrust_lemma_1
-- name    : RobustTrust.lemma_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:41:40.451805+00:00
-- url     : https://prove2.me/theorems/357b6adc-ffe3-5ccd-b6cc-9a82d3948a67
-- title:
--   Lemma 1 — binary state: threshold best response b(μ̲, μ̄) of the misaligned adviser
-- statement:
--   In a binary-state regular problem with $U\in C^2[0,1]$ and $U''>0$ on $(0,1)$, let $\sigma$ be a TRS with trust region $[\underline\mu,\bar\mu]$, $0\le\underline\mu<\bar\mu\le1$. For an adviser belief $\mu\in[0,1]$: if $\mu\le b(\underline\mu,\bar\mu)$, every message $m\ge\bar\mu$ minimizes the agent's payoff $U(\hat\sigma(m'),\mu)$ over all messages $m'$; if $\mu\ge b(\underline\mu,\bar\mu)$, every message $m\le\underline\mu$ does.
--
--   Differences from the source:
--   - encoding: A a compact metric set; all functions measurable (fn. 6); u uniformly integrably bounded (fn. 7) → A nonempty; u jointly measurable in (a, θ) for each ω; θ ↦ sup_a |u(a, ω, θ)| integrable (Integrable includes a.e. measurability); reason: the agent must be able to choose an action; footnote 6 requires every function to be measurable
--   - reading: Definition 1's clauses for m ∈ T and m ∉ T ('for all' read 'for almost all', fn. 6) → both clauses at every message m ∈ ∆(Ω); P : ∆(Ω) → T an arbitrary function; reason: the misaligned adviser may send any message, so no message is negligible; the proof of Theorem 1 constructs the clauses at every message; Definition 1 does not ask P to be measurable
--   - encoding: binary beliefs μ ∈ [0, 1] (probability of ω = 1); τ a density on M = [0, 1]; U ∈ C²[0, 1] → Ω = Fin 2 with beliefs binBelief x = (1 − x, x); τ = binTau dens, the image of dens·Lebesgue on [0, 1]; U(x) = indirectU D (binBelief x); U'' = secondDeriv U, derivatives within [0, 1]; reason: same objects; one-sided derivatives at the endpoints of [0, 1]
--   - generalization: Section 4 standing assumptions include the density of the adviser's posterior → no assumption on τ (and none on α); reason: the misaligned adviser's best response does not involve τ or α; the Section 4 setting is a special case
--   - reading: 'finds it optimal to send any message m ≥ μ̄' → every such m minimizes U(σ̂(m'), μ) over all messages m' ∈ ∆(Ω); reason: the misaligned adviser minimizes the agent's payoff at his belief (proof, Appendix A.5)
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Lemma 1, p. 25 (PDF 26); proof Appendix A.5

import Mathlib
import Definitions.hex_17.hex_45.Def_RobustTrust_Binary
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

/-- Lemma 1 (arXiv:2602.09490v3, Lemma 1, p. 25 (PDF 26); proof Appendix A.5). When the agent
commits to a TRS with trust region `T = [μ̲, μ̄]`, `μ̲ < μ̄`, the misaligned adviser with belief
`μ ∈ [0, 1]` finds it optimal to send any message `m ≥ μ̄` if `μ ≤ b(μ̲, μ̄)` and any message
`m ≤ μ̲` if `μ ≥ b(μ̲, μ̄)`, with `b` of (7).

**Formalization Note.** "Finds it optimal to send `m`" means: `m` minimizes the agent's payoff
`U(σ̂(m'), μ)` over all messages `m' ∈ [0, 1]`. Only the Section 4 assumptions on the decision
problem (regularity; `U ∈ C²[0, 1]` with `U'' > 0` on `(0, 1)`) are assumed; the density of the
adviser's posterior plays no role. -/
theorem lemma_1 (D : DecisionProblem (Fin 2)) (hD : D.IsAdmissible) (hreg : IsRegular D)
    (hC2 : ContDiffOn ℝ 2 (binU D) (Icc 0 1))
    (hpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < secondDeriv (binU D) x)
    (lo hi : ℝ) (hlo : 0 ≤ lo) (hlh : lo < hi) (hhi : hi ≤ 1) (σ : AgentStrat D)
    (P : Belief (Fin 2) → Belief (Fin 2)) (hσ : IsTRS D σ (trustInterval lo hi) P)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    (x ≤ cutoffB (secondDeriv (binU D)) lo hi →
        ∀ m m' : Belief (Fin 2), hi ≤ m.1 1 →
          privPayoff D (privAt D σ m) (binBelief x) ≤ privPayoff D (privAt D σ m') (binBelief x)) ∧
      (cutoffB (secondDeriv (binU D)) lo hi ≤ x →
        ∀ m m' : Belief (Fin 2), m.1 1 ≤ lo →
          privPayoff D (privAt D σ m) (binBelief x) ≤ privPayoff D (privAt D σ m') (binBelief x)) := by sorry

end RobustTrust
