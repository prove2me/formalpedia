-- Prove2me | Theorems.hex_1a.hex_88.Thm_RobustTrust_proposition_2
-- name    : RobustTrust.proposition_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:41:09.759801+00:00
-- url     : https://prove2.me/theorems/1a8806f8-84e6-5d03-87f9-1666957d9980
-- title:
--   Proposition 2 (Change in Alignment) — trust-interval endpoints strictly and continuously monotone in α ≥ 1/2
-- statement:
--   Under the Section 4 assumptions, if $[\underline\mu(\alpha),\bar\mu(\alpha)]$ is the optimal trust interval for every $\alpha\in[1/2,1]$, then $\underline\mu$ is strictly decreasing and continuous on $[1/2,1]$ and $\bar\mu$ is strictly increasing and continuous on $[1/2,1]$.
--
--   Differences from the source:
--   - encoding: adviser's signal π : Ω → ∆(S), signals identified with posteriors, τ their distribution → adviser information (μ₀, τ): τ a probability measure on ∆(Ω) with barycenter μ₀ of full support (IsAdviserInfo); the state–posterior joint law is s(ω) τ(ds); reason: posterior identification of p. 9; μ₀(ω) π(ds | ω) = s(ω) τ(ds), the same joint law of (ω, s)
--   - encoding: misaligned strategy β : M → ∆(∆(Ω)) → a Markov kernel on all of ∆(Ω) (ReportStrat); reason: only τ-almost-every value of β enters any payoff and every kernel on M extends to ∆(Ω)
--   - encoding: A a compact metric set; all functions measurable (fn. 6); u uniformly integrably bounded (fn. 7) → A nonempty; u jointly measurable in (a, θ) for each ω; θ ↦ sup_a |u(a, ω, θ)| integrable (Integrable includes a.e. measurability); reason: the agent must be able to choose an action; footnote 6 requires every function to be measurable
--   - encoding: V(σ) = inf_β V(β, σ), V* = sup_σ V(σ), optimal σ* attains V* → real ⨅/⨆ over all kernels; IsOptimal σ: V(σ') ≤ V(σ) for every σ'; reason: the families are nonempty and bounded under the standing assumptions, so these are the true inf/sup; attaining the sup is the same as dominating every strategy
--   - reading: Definition 1's clauses for m ∈ T and m ∉ T ('for all' read 'for almost all', fn. 6) → both clauses at every message m ∈ ∆(Ω); P : ∆(Ω) → T an arbitrary function; reason: the misaligned adviser may send any message, so no message is negligible; the proof of Theorem 1 constructs the clauses at every message; Definition 1 does not ask P to be measurable
--   - reading: 'equivalent': together with some corresponding adviser's adversarial strategies, the two strategies induce the same joint distribution over states, types, messages and actions → ∃ β adversarial against σ and β' adversarial against σ' with equal probabilities of {ω} × S for every ω and every measurable S ⊆ Θ × ∆(Ω) × A; reason: literal quantifier (each strategy with its own adversarial strategy); Ω is finite and discrete, so this is equality of the joint laws
--   - encoding: binary beliefs μ ∈ [0, 1] (probability of ω = 1); τ a density on M = [0, 1]; U ∈ C²[0, 1] → Ω = Fin 2 with beliefs binBelief x = (1 − x, x); τ = binTau dens, the image of dens·Lebesgue on [0, 1]; U(x) = indirectU D (binBelief x); U'' = secondDeriv U, derivatives within [0, 1]; reason: same objects; one-sided derivatives at the endpoints of [0, 1]
--   - reading: μ̲(α), μ̄(α), the endpoints of the trust region of Proposition 1 → any functions with [μ̲(α), μ̄(α)] the optimal trust interval (IsOptimalTrustInterval) for every α ∈ [1/2, 1]; reason: Proposition 1's trust region: some optimal strategy is a TRS with it and every optimal strategy is equivalent to one
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Proposition 2, p. 27 (PDF 28); proof Appendix A.7

import Mathlib
import Definitions.hex_17.hex_45.Def_RobustTrust_Binary
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

/-- Proposition 2 (Change in Alignment) (arXiv:2602.09490v3, Proposition 2, p. 27 (PDF 28);
proof Appendix A.7). Under the Section 4 assumptions, when `α ≥ 1/2`, the lower endpoint `μ̲(α)`
of the optimal trust region is strictly and continuously decreasing in `α` and the upper
endpoint `μ̄(α)` is strictly and continuously increasing in `α`, on all of `[1/2, 1]`.

**Formalization Note.** `μ̲(α)`, `μ̄(α)` are any functions such that `[μ̲(α), μ̄(α)]` is the
optimal trust region of Proposition 1 at every `α ∈ [1/2, 1]` (`IsOptimalTrustInterval`). -/
theorem proposition_2 (D : DecisionProblem (Fin 2)) (τ : Measure (Belief (Fin 2))) (dens : ℝ → ℝ)
    (hS : IsBinarySetting D τ dens) (lo hi : ℝ → ℝ)
    (hT : ∀ α ∈ Icc (1 / 2 : ℝ) 1, IsOptimalTrustInterval D τ α (lo α) (hi α)) :
    StrictAntiOn lo (Icc (1 / 2 : ℝ) 1) ∧ ContinuousOn lo (Icc (1 / 2 : ℝ) 1) ∧
      StrictMonoOn hi (Icc (1 / 2 : ℝ) 1) ∧ ContinuousOn hi (Icc (1 / 2 : ℝ) 1) := by sorry

end RobustTrust
