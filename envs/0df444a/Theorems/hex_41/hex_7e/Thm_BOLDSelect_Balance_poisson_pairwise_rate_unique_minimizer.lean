-- Prove2me | Theorems.hex_41.hex_7e.Thm_BOLDSelect_Balance_poisson_pairwise_rate_unique_minimizer
-- name    : BOLDSelect.Balance.poisson_pairwise_rate_unique_minimizer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T16:04:23.10122+00:00
-- url     : https://prove2.me/theorems/417ed17f-867d-52aa-9e05-8b60cb830bad
-- title:
--   Poisson: the infimum in (4) is attained at a unique point
-- statement:
--   **Poisson outputs: the infimum in (4) is attained at a unique point.**
--
--   Consider $M$ alternatives with Poisson output distributions, alternative $x$ having mean $\lambda_x>0$. The Cramér rate function is
--   $$I_x(u;\lambda_x)=u\log\frac{u}{\lambda_x}-u+\lambda_x,\qquad u>0 .$$
--   Let $x^*$ be an alternative and $x$ another one with $\lambda_x<\lambda_{x^*}$, and let $\gamma_{x^*},\gamma_x>0$ be sampling proportions. The pairwise exponent (4) is
--   $$\Gamma_x(\gamma_{x^*},\gamma_x;\lambda)=\inf_{u\in[\lambda_x,\lambda_{x^*}]}\ \gamma_{x^*}I_{x^*}(u;\lambda_{x^*})+\gamma_xI_x(u;\lambda_x).$$
--   Let $U$ be the weighted geometric mean
--   $$U=\exp\Big(\frac{\gamma_{x^*}\log\lambda_{x^*}+\gamma_x\log\lambda_x}{\gamma_{x^*}+\gamma_x}\Big)=\lambda_{x^*}^{\gamma_{x^*}/(\gamma_{x^*}+\gamma_x)}\,\lambda_x^{\gamma_x/(\gamma_{x^*}+\gamma_x)} .$$
--   Then:
--
--   1. $\lambda_x<U<\lambda_{x^*}$;
--   2. the infimum is attained at $U$;
--   3. $U$ is the only point of $[\lambda_x,\lambda_{x^*}]$ at which it is attained.
--
--   This confirms, for Poisson outputs, the paper's statement (p. 3371) that the infimum in (4) is achieved at a unique $u$. That uniqueness is what makes the root $u_{x^*,x}(\alpha_{x^*},\alpha_x)$ in the total balance condition (5) well defined. The statement can fail for general output families.
--
--   **Formalization Note** The rates are the platform's `rateE` (the Legendre transform of the log-MGF, read in $[0,\infty]$) for the family $\theta\mapsto\mathrm{Poisson}(\theta)$ pushed forward to $\mathbb R$. "Attained at $v$" means that the objective's value at $v$ equals the infimum over the closed interval.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3371: Gamma_x(alpha_x*, alpha_x; mu) = inf over u in [mu_x, mu_x*] of alpha_x* I_x*(u; mu_x*) + alpha_x I_x(u; mu_x), eq. (4), and the claim that the infimum in (4) is achieved at a unique u; Poisson family

import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

theorem poisson_pairwise_rate_unique_minimizer {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (lam : Fin M → ℝ) (hlam : ∀ x, 0 < lam x) (xstar w : Fin M) (hw : lam w < lam xstar)
    (γ : Fin M → ℝ) (hγ : ∀ x, 0 < γ x) :
    let U := Real.exp ((γ xstar * Real.log (lam xstar) + γ w * Real.log (lam w)) / (γ xstar + γ w))
    U ∈ Ioo (lam w) (lam xstar) ∧
      ENNReal.ofReal (γ xstar) * rateE Fam xstar U (lam xstar) +
          ENNReal.ofReal (γ w) * rateE Fam w U (lam w) =
        (⨅ v ∈ Icc (lam w) (lam xstar), ENNReal.ofReal (γ xstar) * rateE Fam xstar v (lam xstar) +
          ENNReal.ofReal (γ w) * rateE Fam w v (lam w)) ∧
      ∀ v ∈ Icc (lam w) (lam xstar),
        ENNReal.ofReal (γ xstar) * rateE Fam xstar v (lam xstar) +
            ENNReal.ofReal (γ w) * rateE Fam w v (lam w) =
          (⨅ v' ∈ Icc (lam w) (lam xstar),
            ENNReal.ofReal (γ xstar) * rateE Fam xstar v' (lam xstar) +
            ENNReal.ofReal (γ w) * rateE Fam w v' (lam w)) → v = U := by sorry

end BOLDSelect.Balance
