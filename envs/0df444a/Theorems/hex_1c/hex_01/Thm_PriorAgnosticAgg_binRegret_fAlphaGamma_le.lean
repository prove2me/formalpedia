-- Prove2me | Theorems.hex_1c.hex_01.Thm_PriorAgnosticAgg_binRegret_fAlphaGamma_le
-- name    : PriorAgnosticAgg.binRegret_fAlphaGamma_le
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-18T07:10:27.398609+00:00
-- url     : https://prove2.me/theorems/1c01c370-c5cc-51f2-8034-a545a0f6d55d
-- title:
--   Seven-variable regret bound for $f_{0.656089,\,0.498268}$
-- statement:
--   Let $f_{\alpha,\gamma}$ be the generalized log-odds aggregator with $\alpha=0.656089$ and $\gamma=0.498268$, evaluated at the prior mean $\mu$:
--   $$\operatorname{logit} f_{\alpha,\gamma}(x_1,x_2)=\alpha\operatorname{logit}x_1+\alpha\operatorname{logit}x_2-\gamma\operatorname{logit}\mu,$$
--   with the extended log-odds convention on the boundary. For every state space $0\le\theta_1\le\theta_2\le1$, every prior $\lambda=\Pr[\theta=\theta_2]\in[0,1]$ with prior mean $\mu=(1-\lambda)\theta_1+\lambda\theta_2$, and all binary-signal probabilities $u_i,v_i\in[0,1]$,
--   $$\mathrm{binRegret}\big(f_{0.656089,\,0.498268}^{(\mu)};\theta_1,\theta_2,\lambda,u_1,v_1,u_2,v_2\big)\le 0.02279 .$$
--
--   This is the seven-variable optimization in the proof of Proposition 5.3. The source reports the maximum $\approx0.022763$, attained at $\theta_1=0$, $\theta_2\approx0.79570$, $\mu\approx0.49908$, with reports $\approx0.18165$ and $\approx0.79570$ for both experts. The bound $0.02279$ lies strictly below the $0.0228$ of Proposition 5.3. Together with the reduction to binary signals at a fixed prior, it gives Proposition 5.3.
-- source:
--   Chen, Peng, Tang, arXiv:2604.24517v2, proof of Proposition 5.3, pp. 23-24 (reported maximum 0.022763)

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret
import Definitions.hex_d9.hex_e1.Def_PriorAgnosticAgg_fAlphaGamma

namespace PriorAgnosticAgg

/-- The seven-variable bound behind Proposition 5.3 (arXiv:2604.24517v2, pp. 23-24): for every state
space `0 ≤ θ₁ ≤ θ₂ ≤ 1`, every prior `λ ∈ [0,1]` with prior mean `μ = (1 − λ) θ₁ + λ θ₂`, and all
binary-signal probabilities `u_i, v_i ∈ [0,1]`, the regret of the generalized log-odds aggregator
`f_{0.656089, 0.498268}` (evaluated at `μ`) on the conditionally independent binary-signal structure
is at most `0.02279` (the paper reports the maximum `≈ 0.022763`). -/
theorem binRegret_fAlphaGamma_le (θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ) (h₀ : 0 ≤ θ₁) (h₁₂ : θ₁ ≤ θ₂)
    (h₁ : θ₂ ≤ 1) (hlam : lam ∈ Set.Icc (0:ℝ) 1) (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1)
    (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    binRegret (fAlphaGamma 0.656089 0.498268 ((1 - lam) * θ₁ + lam * θ₂)) θ₁ θ₂ lam u₁ v₁ u₂ v₂
      ≤ 0.02279 := by sorry

end PriorAgnosticAgg
