-- Prove2me | Theorems.hex_2f.hex_dc.Thm_RobustTrust_tre_equivalence
-- name    : RobustTrust.tre_equivalence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:36:12.45929+00:00
-- url     : https://prove2.me/theorems/2fdc9de3-9fe4-5386-b4ad-f35f79ecd8a3
-- title:
--   Uniqueness of optimal strategies around a trust region equilibrium
-- statement:
--   Let $D$ be an admissible decision problem that is **regular** (all Bayes-optimal private strategies at a belief have the same payoff profile), let $(\mu_0,\tau)$ be the adviser's information and $\alpha\in[0,1]$ the alignment probability.
--
--   Suppose $(\sigma^*,\beta^*)$ is a *trust region equilibrium in the strong sense*:
--   1. $\sigma^*$ is a trust region strategy with trust region $T$ and projection $P$ (Definition 1);
--   2. the misaligned adviser's strategy $\beta^*$ sends only messages in $M=\operatorname{supp}\tau$ and is adversarial against $\sigma^*$;
--   3. $p$ is a version of the interim belief $P_{\beta^*}(\cdot\mid m)$, and for **every** message $m\in\Delta(\Omega)$ the private strategy $\hat\sigma^*(m)$ is Bayes-optimal at $p(m)$.
--
--   Then $\sigma^*$ is optimal, and every optimal strategy $\sigma$ is equivalent to a strategy $\sigma'$ that is a trust region strategy with the same trust region $T$ and projection $P$ and is robustly rationalizable:
--   $$\sigma\ \text{optimal}\ \Longrightarrow\ \exists\,\sigma' :\ \sigma'\ \text{is a TRS for }(T,P),\ \sigma'\ \text{is robustly rationalizable},\ \sigma\sim\sigma'.$$
--
--   This is the uniqueness step behind the phrase "the optimal strategy is unique and robustly rationalizable" in Proposition 1: by the saddle-point property (Section 3.4), any optimal $\sigma$ is a best response to $\beta^*$, so $\hat\sigma(m)$ is Bayes-optimal at $p(m)$ for almost every message, and by regularity it then has the same payoff profile as $\hat\sigma^*(m)$; changing $\sigma$ on the remaining null set of messages yields $\sigma'$ without changing the joint law of states, types, messages and actions.
-- source:
--   Dworczak & Smolin, Robust Trust, arXiv:2602.09490v3, Section 3.4 (saddle point, pp. 18-21 (PDF 19-22)) and the uniqueness claim of Proposition 1, p. 26 (PDF 27), proof Appendix A.6, p. 63 (PDF 64)

import Mathlib
import Definitions.hex_1d.hex_08.Def_RobustTrust_Rationalizable
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

theorem tre_equivalence {Ω : Type} [Fintype Ω] (D : DecisionProblem Ω) (hD : D.IsAdmissible)
    (hreg : IsRegular D) (μ₀ : Belief Ω) (τ : Measure (Belief Ω)) (hτ : IsAdviserInfo μ₀ τ)
    (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) (σs : AgentStrat D) (βs : ReportStrat Ω)
    (p : Belief Ω → Belief Ω) (T : Set (Belief Ω)) (P : Belief Ω → Belief Ω)
    (hβM : ∀ s ∈ adviserSupport τ, βs.1 s (adviserSupport τ)ᶜ = 0)
    (hadv : IsAdversarial D τ α σs βs) (hp : IsPosterior τ α βs p)
    (hbo : ∀ m, IsBayesOptimal D (p m) (privAt D σs m)) (htrs : IsTRS D σs T P) :
    IsOptimal D τ α σs ∧ ∀ σ : AgentStrat D, IsOptimal D τ α σ →
      ∃ σ' : AgentStrat D, IsTRS D σ' T P ∧ IsRR D τ α σ' ∧ Equivalent D τ α σ σ' := by sorry

end RobustTrust
