-- Prove2me | Theorems.hex_3e.hex_80.Thm_RobustTrust_lemma_3
-- name    : RobustTrust.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:38:48.730906+00:00
-- url     : https://prove2.me/theorems/3e80f150-72d9-5aa9-b844-f9785bbf51f6
-- title:
--   Lemma 3 — V(g) formula; V* = sup_g V(g) = max over menus of G; maximizing selections are optimal
-- statement:
--   For every measurable $g:\Delta(\Omega)\to W$, $V(g)=\int[\alpha s\cdot g(s)+(1-\alpha)\ell_{K_g}(s)]\tau(ds)$. Moreover $V^*=\sup_g V(g)$, some menu $C^*\in K_c(W)$ maximizes $G$ with $G(C^*)=V^*$, and if $C^*$ maximizes $G$ then every strategy whose payoff map is a selection $g^*(m)\in\arg\max_{w\in C^*}m\cdot w$ is optimal.
--
--   Differences from the source:
--   - encoding: adviser's signal π : Ω → ∆(S), signals identified with posteriors, τ their distribution → adviser information (μ₀, τ): τ a probability measure on ∆(Ω) with barycenter μ₀ of full support (IsAdviserInfo); the state–posterior joint law is s(ω) τ(ds); reason: posterior identification of p. 9; μ₀(ω) π(ds | ω) = s(ω) τ(ds), the same joint law of (ω, s)
--   - encoding: misaligned strategy β : M → ∆(∆(Ω)) → a Markov kernel on all of ∆(Ω) (ReportStrat); reason: only τ-almost-every value of β enters any payoff and every kernel on M extends to ∆(Ω)
--   - encoding: A a compact metric set; all functions measurable (fn. 6); u uniformly integrably bounded (fn. 7) → A nonempty; u jointly measurable in (a, θ) for each ω; θ ↦ sup_a |u(a, ω, θ)| integrable (Integrable includes a.e. measurability); reason: the agent must be able to choose an action; footnote 6 requires every function to be measurable
--   - encoding: V(σ) = inf_β V(β, σ), V* = sup_σ V(σ), optimal σ* attains V* → real ⨅/⨆ over all kernels; IsOptimal σ: V(σ') ≤ V(σ) for every σ'; reason: the families are nonempty and bounded under the standing assumptions, so these are the true inf/sup; attaining the sup is the same as dominating every strategy
--   - reading: any measurable selection g*(m) ∈ argmax_{w∈C*} m·w corresponds to an optimal strategy → every strategy σ whose payoff map g_σ is such a selection is optimal; reason: by Lemma 2 the selections are exactly the payoff maps g_σ of strategies
--   - encoding: max_{C ∈ K_c(W)} G(C) → ∃ menu C with G(C) = V* and G(C') ≤ G(C) for every menu C'; reason: attainment of the maximum written out
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Lemma 3, p. 45 (PDF 46)

import Mathlib
import Definitions.hex_c4.hex_02.Def_RobustTrust_Menus
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

/-- Lemma 3 (arXiv:2602.09490v3, Lemma 3, p. 45 (PDF 46)). For every measurable `g : ∆(Ω) → W`,
`V(g) = ∫_M [α s · g(s) + (1 − α) ℓ_{K_g}(s)] τ(ds)`. Moreover
`V* = sup_{g : ∆(Ω) → W} V(g) = max_{C ∈ K_c(W)} G(C)`, and if `C*` maximizes `G`, then any
measurable selection `g*(m) ∈ argmax_{w ∈ C*} m · w` corresponds to an optimal strategy.

**Formalization Note.** The supremum is over measurable `g` (footnote 6). The last clause is
stated for every strategy `σ` whose payoff mapping `g_σ` is such a selection; by Lemma 2 every
measurable selection is `g_σ` for some `σ`. -/
theorem lemma_3 {Ω : Type} [Fintype Ω] (D : DecisionProblem Ω) (hD : D.IsAdmissible) (μ₀ : Belief Ω) (τ : Measure (Belief Ω))
    (hτ : IsAdviserInfo μ₀ τ) (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) :
    (∀ g : Belief Ω → Ω → ℝ, IsProfileMap D g →
        worstCaseG τ α g = ∫ s, (α * dot s.1 (g s) + (1 - α) * lowerSupp (profileHull g) s) ∂τ) ∧
      optValue D τ α = ⨆ g : {g : Belief Ω → Ω → ℝ // IsProfileMap D g}, worstCaseG τ α g.1 ∧
      (∃ C : Set (Ω → ℝ), IsMenu D C ∧ menuValue τ α C = optValue D τ α ∧
        ∀ C' : Set (Ω → ℝ), IsMenu D C' → menuValue τ α C' ≤ menuValue τ α C) ∧
      ∀ C : Set (Ω → ℝ), IsMenu D C →
        (∀ C' : Set (Ω → ℝ), IsMenu D C' → menuValue τ α C' ≤ menuValue τ α C) →
        ∀ σ : AgentStrat D,
          (∀ m, stratProfile D σ m ∈ C ∧ ∀ w ∈ C, dot m.1 w ≤ dot m.1 (stratProfile D σ m)) →
          IsOptimal D τ α σ := by sorry

end RobustTrust
