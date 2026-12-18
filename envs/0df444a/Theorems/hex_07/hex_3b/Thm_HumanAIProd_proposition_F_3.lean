-- Prove2me | Theorems.hex_07.hex_3b.Thm_HumanAIProd_proposition_F_3
-- name    : HumanAIProd.proposition_F_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:56:26.117057+00:00
-- url     : https://prove2.me/theorems/073b5571-84d1-583b-a66f-5a0d04772474
-- title:
--   Proposition F.3 — forward-looking agents: P_δ decreasing just left of a^δ₁ when Δ₁ > Ω₁ and μ is large
-- statement:
--   Forward-looking model of Appendix F.1 ($p$ of the Section 2 class, $c(e)=\gamma e$, $h(s,a)=s+a$, $\lambda$ increasing, concave and twice differentiable, two states $0\le s_1<s_2$). For every discount rate $\delta>0$ there is $\bar\mu_\delta>0$ such that for every $\mu>\bar\mu_\delta$ and every solution of (18)–(19) satisfying footnote 14: if $\Delta_1>\Omega_1$, then $a^\delta_1=\inf\{a\ge0:e^\star_\delta(s_1,a)=0\}$ is finite (the set is nonempty) and there is $\tau<a^\delta_1$ such that $P_\delta$ is (strictly) decreasing on $(\tau,a^\delta_1]$ (for $a\ge0$). Here $\Delta_1=\frac{\lambda'(0)}{\lambda(0)}-\frac{p'(x^\star+s_2-s_1)}{p(x^\star+s_2-s_1)-p(x^\star)}$ and $\Omega_1=\frac{\gamma}{-p''(x^\star)}\big(\frac{\lambda'(0)}{\lambda(0)}\frac{p'(x^\star+s_2-s_1)-\gamma}{p(x^\star+s_2-s_1)-p(x^\star)}-\frac{\lambda''(0)}{\lambda(0)}\big)$, both required to be defined.
--
--   Differences from the source:
--   - encoding: functions of s, e, x, a ≥ 0 differentiable on [0, ∞) (one-sided at 0) → functions ℝ → ℝ differentiable on ℝ, with sign, monotonicity and concavity required on [0, ∞) only; reason: every such function extends to ℝ (Taylor polynomial at 0) without changing its values or derivatives at points ≥ 0, and the statement only evaluates at points ≥ 0
--   - encoding: limsup_{x→∞} p(x)/x < γ (p. 7) → p(x) ≤ c x for all large x, for some c < γ; reason: equivalent formulations
--   - encoding: V_δ(s, a) = max over effort policies of the discounted utility (p. 50) → every solution (V₁, V₂) of the HJB system (18)–(19) for a ≥ 0, maxima attained; reason: the analysis of Appendix F uses only (18)–(19); Remark F.1's uniqueness is not proved, so the statement covers every solution
--   - encoding: footnote 14: limsup_{x→∞} (p(x) + ρλ(x))/x < γ → for each a ≥ 0, p(x) + ρ_δ(a)λ(x) ≤ c x for large x, some c < γ; reason: the assumption is needed for the ρ that occur, ρ = ρ_δ(a)
--   - reading: λ increasing, concave and twice differentiable (Appendix F.1, p. 51) → IsTransition λ (positive, strictly increasing, concave, differentiable) and deriv λ differentiable; reason: Section 2 and Appendix F.1 standing assumptions
--   - encoding: 'P is decreasing on (τ, endpoint]' → StrictAntiOn on (τ, endpoint] ∩ [0, ∞); reason: AI levels are ≥ 0 (Section 2); the proofs give P' < 0 on the interval
--   - encoding: Δ₁ > Ω₁ → p(x⋆ + s₂ − s₁) − p(x⋆) > 0, p''(x⋆) ≠ 0 and Ω₁ < Δ₁; reason: Δ₁ and Ω₁ are undefined otherwise (division by 0); this only excludes undefined cases
--   - encoding: a^δ₁ = inf{a ≥ 0 : e⋆_δ(s₁, a) = 0}, finite for large μ (footnote 15) → the set is asserted nonempty and a^δ₁ is its sInf; reason: footnote 15 asserts finiteness; asserting it in the conclusion keeps sInf ∅ = 0 from giving a vacuous statement
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Proposition F.3, p. 53

import Definitions.hex_80.hex_0e.Def_HumanAIProd_Forward

namespace HumanAIProd

open Set

/-- Proposition F.3 (arXiv:2605.11350v2, p. 53). Forward-looking model with a concave production
function `p`, `c(e) = γe`, `λ` increasing, concave and twice differentiable, and two states
`0 ≤ s₁ < s₂`. For every discount rate `δ > 0` there is `μ̄_δ > 0` such that for every `μ > μ̄_δ`
and every solution of (18)–(19) satisfying footnote 14: when `Δ₁ > Ω₁`, the point
`a^δ₁ = inf{a ≥ 0 : e⋆_δ(s₁, a) = 0}` is finite (footnote 15) and there is `τ < a^δ₁` such that
`P_δ(a)` is (strictly) decreasing on `(τ, a^δ₁]` (within `a ≥ 0`). -/
theorem proposition_F_3 (p lam : ℝ → ℝ) (γ s1 s2 δ : ℝ) (hγ : 0 < γ) (hp : IsProductionFn p γ)
    (hlam : IsTransition lam) (hlam2 : Differentiable ℝ (deriv lam)) (hs1 : 0 ≤ s1)
    (hs12 : s1 < s2) (hδ : 0 < δ) :
    ∃ μbar : ℝ, 0 < μbar ∧ ∀ μ : ℝ, μbar < μ → ∀ V1 V2 : ℝ → ℝ,
      IsHJB p lam γ s1 s2 δ μ V1 V2 → Footnote14 p lam γ (rhoGap V1 V2) →
      DeltaGtOmega p lam γ (xstar p γ) s1 s2 →
      {a : ℝ | 0 ≤ a ∧ effortD p lam γ s1 (rhoGap V1 V2) a = 0}.Nonempty ∧
        ∃ τ : ℝ, τ < sInf {a : ℝ | 0 ≤ a ∧ effortD p lam γ s1 (rhoGap V1 V2) a = 0} ∧
          StrictAntiOn (prodD p lam γ s1 s2 μ (rhoGap V1 V2))
            (Ioc τ (sInf {a : ℝ | 0 ≤ a ∧ effortD p lam γ s1 (rhoGap V1 V2) a = 0}) ∩ Ici 0) := by sorry

end HumanAIProd
