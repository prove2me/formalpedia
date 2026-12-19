-- Prove2me | Theorems.hex_45.hex_01.Thm_HumanAIProd_lemma_B_2
-- name    : HumanAIProd.lemma_B_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:51:10.073584+00:00
-- url     : https://prove2.me/theorems/4501295a-c6c5-5392-8432-4a4bc7d5fa27
-- title:
--   Lemma B.2 — bound on the productivity ratio P(x⋆)/P(x⋆ − z) when λ(0) < μ
-- statement:
--   Let $p$ be of the Section 2 class, $c(e)=\gamma e$, $\lambda$ an increasing concave transition function, $\mu>0$, $h(s,a)=s+a$ and a skill set $0=s_1<s_2<\dots<s_N$ with $N\ge2$. If $0\le z\le\min(x^\star,s_2)$ and $\lambda(0)<\mu$, then
--   $$\frac{P(x^\star)}{P(x^\star-z)}\le\frac{p(x^\star)+(N-1)\frac{\lambda(0)}{\mu}p(x^\star+s_N)}{\frac1{1+\lambda(z)/\mu}\Big(p(x^\star)+\frac{\lambda(z)}{\mu}p(x^\star+s_2-z)\Big)},$$
--   stated with both denominators cleared: $P(x^\star)\cdot\frac{p(x^\star)+\frac{\lambda(z)}{\mu}p(x^\star+s_2-z)}{1+\lambda(z)/\mu}\le\big(p(x^\star)+(N-1)\frac{\lambda(0)}{\mu}p(x^\star+s_N)\big)P(x^\star-z)$.
--
--   Differences from the source:
--   - encoding: functions of s, e, x, a ≥ 0 differentiable on [0, ∞) (one-sided at 0) → functions ℝ → ℝ differentiable on ℝ, with sign, monotonicity and concavity required on [0, ∞) only; reason: every such function extends to ℝ (Taylor polynomial at 0) without changing its values or derivatives at points ≥ 0, and the statement only evaluates at points ≥ 0
--   - encoding: limsup_{x→∞} p(x)/x < γ (p. 7) → p(x) ≤ c x for all large x, for some c < γ; reason: equivalent formulations
--   - encoding: π is the steady state of the birth–death chain, given by Equation (2) through Lemma A.1 ([GS01]) → π defined by the closed form (2); reason: Lemma A.1 is quoted from [GS01] and excluded from the mission; (2) is the paper's own formula
--   - encoding: S = (s₁ < s₂ < ⋯ < s_N) ∈ 𝒮, skills s ≥ 0 → N ≥ 1 and s : ℕ → ℝ used at indices 1, …, N with 0 ≤ s₁ < ⋯ < s_N; reason: the same skill sets
--   - reading: 'increasing' (h, λ, v, and b, w, φ of Appendix B.1) versus '(weakly) increasing' → 'increasing' is strict (StrictMonoOn), '(weakly) increasing' is MonotoneOn; reason: the paper marks weak monotonicity explicitly as '(weakly)' and calls h 'strictly increasing' in the proofs of Lemmas 4.3 and C.2 (p. 37)
--   - encoding: the ratio inequality P(x⋆)/P(x⋆ − z) ≤ Num/Den → P(x⋆)·Den ≤ Num·P(x⋆ − z); reason: equivalent when P(x⋆ − z) > 0 and Den > 0 (both hold whenever p(x⋆) > 0); the cleared form avoids Lean's x/0 = 0
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Lemma B.2, p. 28

import Definitions.hex_b5.hex_e4.Def_HumanAIProd_Model

namespace HumanAIProd

/-- Lemma B.2 (arXiv:2605.11350v2, p. 28). With `h(s, a) = s + a`, a skill set
`0 = s₁ < s₂ < ⋯ < s_N` (`N ≥ 2`), `0 ≤ z ≤ min(x⋆, s₂)` and `λ(0) < μ`,
`P(x⋆)/P(x⋆ − z) ≤ (p(x⋆) + (N − 1)(λ(0)/μ) p(x⋆ + s_N)) /
  ((1/(1 + λ(z)/μ)) (p(x⋆) + (λ(z)/μ) p(x⋆ + s₂ − z)))`,
stated with the denominators cleared. -/
theorem lemma_B_2 (p lam : ℝ → ℝ) (γ μ : ℝ) (N : ℕ) (s : ℕ → ℝ) (z : ℝ) (hγ : 0 < γ)
    (hp : IsProductionFn p γ) (hlam : IsTransition lam) (hμ : 0 < μ) (hN : 2 ≤ N)
    (hS : IsSkillSet N s) (hs1 : s 1 = 0) (hz0 : 0 ≤ z) (hz : z ≤ min (xstar p γ) (s 2))
    (hl : lam 0 < μ) :
    prodSS p (fun s a => s + a) γ lam μ N s (xstar p γ) *
        (1 / (1 + lam z / μ) * (p (xstar p γ) + lam z / μ * p (xstar p γ + s 2 - z))) ≤
      (p (xstar p γ) + ((N : ℝ) - 1) * (lam 0 / μ) * p (xstar p γ + s N)) *
        prodSS p (fun s a => s + a) γ lam μ N s (xstar p γ - z) := by sorry

end HumanAIProd
