-- Prove2me | Theorems.hex_02.hex_ff.Thm_BOLDSelect_Balance_gammaRate_eq_pairwise_rate_poisson
-- name    : BOLDSelect.Balance.gammaRate_eq_pairwise_rate_poisson
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T16:32:27.805519+00:00
-- url     : https://prove2.me/theorems/02ff36a1-69cb-58e0-99b9-f8a4225a2b18
-- title:
--   Poisson: the BOLD rate (11) at the true means equals the pairwise exponent (4)
-- statement:
--   For Poisson outputs, the BOLD quantity (11) evaluated at the true means equals the pairwise large-deviations exponent (4) with the sample counts as weights.
--
--   Let every alternative have Poisson outputs, alternative $z$ having mean $\lambda_z>0$. Let $x^*$ and $x$ be alternatives with $\lambda_x<\lambda_{x^*}$, and let $N$ be sample counts with $N_{x^*}\ge1$ and $N_x\ge1$. Let $u_{x^*,x}$ be the solution of (10) with the sample means replaced by the true means. Then
--   $$\Gamma_{x^*,x}=N_{x^*}I_{x^*}(u_{x^*,x};\lambda_{x^*})+N_xI_x(u_{x^*,x};\lambda_x)=\inf_{u\in[\lambda_x,\lambda_{x^*}]}\ N_{x^*}I_{x^*}(u;\lambda_{x^*})+N_xI_x(u;\lambda_x),$$
--   where $I_z(u;\lambda)=u\log(u/\lambda)-u+\lambda$ is the Poisson rate function.
--
--   This is the precise sense of the remark after (11) (p. 3372) that "$\Gamma^n_{x^*,x}$ is analogous to $\Gamma_x$": when the plug-in means are exact, the BOLD rate (11) is the Glynn–Juneja pairwise exponent (4) at allocation $(N_{x^*},N_x)$. The platform's general version of this identity assumes a parameter space that Poisson laws do not satisfy (`parameterSpace_not_poisson`), so the Poisson case is stated separately here.
--
--   **Formalization Note** `gammaRate Fam N λ x* x` is the platform's (11), computed in $[0,\infty]$ with the chosen root `root Fam N λ x* x` of (10). The family is $\theta\mapsto\mathrm{Poisson}(\theta)$ pushed forward to $\mathbb R$. The counts enter (4) as elements of $[0,\infty]$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2-3, pp. 3370-3372: eq. (4) Gamma_x(alpha_x*, alpha_x; mu), eq. (10)-(11) Gamma^n_(x,y) = N_x I^n_x(u^n_(x,y)) + N_y I^n_y(u^n_(x,y)), and the remark that Gamma^n_(x*,x) is analogous to Gamma_x; Poisson family

import Theorems.hex_64.hex_cc.Thm_BOLDSelect_Balance_gammaRate_poisson
import Theorems.hex_41.hex_7e.Thm_BOLDSelect_Balance_poisson_pairwise_rate_unique_minimizer

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

theorem gammaRate_eq_pairwise_rate_poisson {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (lam : Fin M → ℝ) (hlam : ∀ x, 0 < lam x) (xstar w : Fin M) (hw : lam w < lam xstar)
    (N : Fin M → ℕ) (h1 : 0 < N xstar) (h2 : 0 < N w) :
    gammaRate Fam N lam xstar w =
      ⨅ v ∈ Icc (lam w) (lam xstar), (N xstar : ℝ≥0∞) * rateE Fam xstar v (lam xstar) +
        (N w : ℝ≥0∞) * rateE Fam w v (lam w) := by sorry

end BOLDSelect.Balance
