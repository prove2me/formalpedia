-- Prove2me | Theorems.hex_09.hex_8f.Thm_PriorAgnosticAgg_binRegret_fAlphaGamma_symmetries
-- name    : PriorAgnosticAgg.binRegret_fAlphaGamma_symmetries
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:03:17.269662+00:00
-- url     : https://prove2.me/theorems/098f0ce9-453f-5bc2-952a-a1230f15d7d8
-- title:
--   Symmetries of the regret of $f_{\alpha,\gamma}$ on binary-signal structures
-- statement:
--   Proposition 5.3 bounds the regret of the generalized log-odds aggregator $f^{\mu}_{\alpha,\gamma}$ (Definition 5.2), evaluated at the true prior mean $\mu=(1-\lambda)\theta_1+\lambda\theta_2$. The bound is over all conditionally independent binary-signal structures, parametrized by $(\theta_1,\theta_2,\lambda,u_1,v_1,u_2,v_2)$ with $u_i=\Pr[s_i=\mathrm H\mid\theta_1]$ and $v_i=\Pr[s_i=\mathrm H\mid\theta_2]$. This theorem records two symmetries of that seven-parameter program. For all $\alpha,\gamma$, all $\theta_1,\theta_2\in[0,1]$ and all $\lambda,u_i,v_i\in[0,1]$:
--
--   1. **exchange of experts:** the regret is unchanged when $(u_1,v_1)$ and $(u_2,v_2)$ are exchanged;
--   2. **outcome relabelling:** the regret is unchanged under $(\theta_1,\theta_2,\lambda,u_i,v_i)\mapsto(1-\theta_2,1-\theta_1,1-\lambda,v_i,u_i)$. Here the aggregator is evaluated at the relabelled structure's own prior mean $\lambda(1-\theta_2)+(1-\lambda)(1-\theta_1)=1-\mu$.
--
--   Consequently the worst case of Proposition 5.3 can be searched over half of the parameter space (for example $\lambda\le\tfrac12$), just as for $f_\alpha$ in Theorem 3.2.
--
--   **Formalization Note** The regret on a binary-signal structure is `binRegret f θ₁ θ₂ λ u₁ v₁ u₂ v₂`, and $f^\mu_{\alpha,\gamma}$ is `fAlphaGamma α γ μ`. The relabelled prior mean is written literally as $(1-(1-\lambda))(1-\theta_2)+(1-\lambda)(1-\theta_1)$.
-- source:
--   arXiv:2604.24517v2, Proposition 5.3 and its proof (seven-variable program, following the proof of Theorem 3.2), pp. 22-24; Definition 5.2, p. 22

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret
import Definitions.hex_d9.hex_e1.Def_PriorAgnosticAgg_fAlphaGamma

namespace PriorAgnosticAgg
theorem binRegret_fAlphaGamma_symmetries (α γ θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ)
    (hθ₁ : θ₁ ∈ Set.Icc (0:ℝ) 1) (hθ₂ : θ₂ ∈ Set.Icc (0:ℝ) 1) (hlam : lam ∈ Set.Icc (0:ℝ) 1)
    (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1)
    (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    binRegret (fAlphaGamma α γ ((1 - lam) * θ₁ + lam * θ₂)) θ₁ θ₂ lam u₂ v₂ u₁ v₁
      = binRegret (fAlphaGamma α γ ((1 - lam) * θ₁ + lam * θ₂)) θ₁ θ₂ lam u₁ v₁ u₂ v₂ ∧
    binRegret (fAlphaGamma α γ ((1 - (1 - lam)) * (1 - θ₂) + (1 - lam) * (1 - θ₁)))
        (1 - θ₂) (1 - θ₁) (1 - lam) v₁ u₁ v₂ u₂
      = binRegret (fAlphaGamma α γ ((1 - lam) * θ₁ + lam * θ₂)) θ₁ θ₂ lam u₁ v₁ u₂ v₂ := by sorry
end PriorAgnosticAgg
