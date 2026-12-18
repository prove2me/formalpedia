-- Prove2me | Theorems.hex_38.hex_ab.Thm_RobustTrust_corollary_1
-- name    : RobustTrust.corollary_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:39:26.904282+00:00
-- url     : https://prove2.me/theorems/38ab340c-d40c-57f4-99b5-41243c62959a
-- title:
--   Corollary 1 — Theorem 1 with a non-hollow trust region
-- statement:
--   Theorem 1 remains true with the additional requirement that the trust region is non-hollow: an optimal strategy exists, and every optimal strategy is equivalent to a TRS whose trust region is connected and non-hollow.
--
--   Differences from the source:
--   - encoding: adviser's signal π : Ω → ∆(S), signals identified with posteriors, τ their distribution → adviser information (μ₀, τ): τ a probability measure on ∆(Ω) with barycenter μ₀ of full support (IsAdviserInfo); the state–posterior joint law is s(ω) τ(ds); reason: posterior identification of p. 9; μ₀(ω) π(ds | ω) = s(ω) τ(ds), the same joint law of (ω, s)
--   - encoding: misaligned strategy β : M → ∆(∆(Ω)) → a Markov kernel on all of ∆(Ω) (ReportStrat); reason: only τ-almost-every value of β enters any payoff and every kernel on M extends to ∆(Ω)
--   - encoding: A a compact metric set; all functions measurable (fn. 6); u uniformly integrably bounded (fn. 7) → A nonempty; u jointly measurable in (a, θ) for each ω; θ ↦ sup_a |u(a, ω, θ)| integrable (Integrable includes a.e. measurability); reason: the agent must be able to choose an action; footnote 6 requires every function to be measurable
--   - encoding: V(σ) = inf_β V(β, σ), V* = sup_σ V(σ), optimal σ* attains V* → real ⨅/⨆ over all kernels; IsOptimal σ: V(σ') ≤ V(σ) for every σ'; reason: the families are nonempty and bounded under the standing assumptions, so these are the true inf/sup; attaining the sup is the same as dominating every strategy
--   - reading: Definition 1's clauses for m ∈ T and m ∉ T ('for all' read 'for almost all', fn. 6) → both clauses at every message m ∈ ∆(Ω); P : ∆(Ω) → T an arbitrary function; reason: the misaligned adviser may send any message, so no message is negligible; the proof of Theorem 1 constructs the clauses at every message; Definition 1 does not ask P to be measurable
--   - reading: 'equivalent': together with some corresponding adviser's adversarial strategies, the two strategies induce the same joint distribution over states, types, messages and actions → ∃ β adversarial against σ and β' adversarial against σ' with equal probabilities of {ω} × S for every ω and every measurable S ⊆ Θ × ∆(Ω) × A; reason: literal quantifier (each strategy with its own adversarial strategy); Ω is finite and discrete, so this is equality of the joint laws
--   - encoding: 'every line within the simplex going through x intersects A on both sides of x' → for every direction d ≠ 0 with ∑ d = 0 there are t, t' > 0 with x + t d ∈ A and x − t' d ∈ A; reason: lines through x within the simplex are those with directions parallel to the simplex
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Corollary 1, p. 15 (PDF 16); proof p. 51 (PDF 52)

import Mathlib
import Definitions.hex_da.hex_6e.Def_RobustTrust_TrustRegion
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

/-- Corollary 1 (arXiv:2602.09490v3, Corollary 1, p. 15 (PDF 16); proof p. 51). Theorem 1
remains true with the additional requirement that `T` is non-hollow: an optimal strategy exists,
and any optimal strategy is equivalent to a TRS whose trust region is connected and non-hollow. -/
theorem corollary_1 {Ω : Type} [Fintype Ω] (D : DecisionProblem Ω) (hD : D.IsAdmissible) (μ₀ : Belief Ω) (τ : Measure (Belief Ω))
    (hτ : IsAdviserInfo μ₀ τ) (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) :
    (∃ σ : AgentStrat D, IsOptimal D τ α σ) ∧
      ∀ σ : AgentStrat D, IsOptimal D τ α σ →
        ∃ (σ' : AgentStrat D) (T : Set (Belief Ω)) (P : Belief Ω → Belief Ω),
          IsTRS D σ' T P ∧ IsConnected T ∧ IsNonHollow T ∧ Equivalent D τ α σ σ' := by sorry

end RobustTrust
