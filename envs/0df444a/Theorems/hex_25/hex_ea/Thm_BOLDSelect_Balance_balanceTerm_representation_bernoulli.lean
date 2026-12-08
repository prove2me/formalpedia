-- Prove2me | Theorems.hex_25.hex_ea.Thm_BOLDSelect_Balance_balanceTerm_representation_bernoulli
-- name    : BOLDSelect.Balance.balanceTerm_representation_bernoulli
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:46:01.551398+00:00
-- url     : https://prove2.me/theorems/25ea70c7-436c-5998-9ee1-be4c75e97f41
-- title:
--   Bernoulli: the balance term and $\Gamma/N_x$ are continuous increasing functions of the sampling share
-- statement:
--   For Bernoulli outputs, near the true means, both the balance term of (12) and the normalized rate $\Gamma_{x,y}/N_x$ of (11) depend on the sample sizes only through the share $\lambda$ of $y$, and they do so continuously and strictly increasingly.
--
--   Let every alternative have Bernoulli outputs, so that $I(u;\theta)=K(u,\theta)=u\log\frac u\theta+(1-u)\log\frac{1-u}{1-\theta}$ is the Bernoulli Kullback–Leibler divergence. Let $x$ and $y$ be two alternatives with success probabilities $0<\mu_y<\mu_x<1$, and fix $0<\lambda_0\le\lambda_1<1$. Then there are $r>0$ and two real functions $T$ and $G$ of $(\lambda,s,t)$ with the following properties on the compact region
--
--   $$
--   K=[\lambda_0,\lambda_1]\times[\mu_x-r,\mu_x+r]\times[\mu_y-r,\mu_y+r].
--   $$
--
--   1. $T$ and $G$ are continuous and nonnegative on $K$.
--   2. Both are strictly increasing in $\lambda$: if $(\lambda,s,t)\in K$ and $\lambda<\lambda'\le\lambda_1$, then $T(\lambda,s,t)<T(\lambda',s,t)$ and $G(\lambda,s,t)<G(\lambda',s,t)$.
--   3. For all sample sizes $N$ and means $\theta$ with $(\lambda,\theta_x,\theta_y)\in K$, where $\lambda=N_y/(N_x+N_y)$,
--
--   $$
--   \frac{I_x(u_{x,y};\theta_x)}{I_y(u_{x,y};\theta_y)}=T(\lambda,\theta_x,\theta_y),\qquad \Gamma_{x,y}=N_x\,G(\lambda,\theta_x,\theta_y).
--   $$
--
--   This scale invariance underlies the paper's arguments for Theorems 3 and 4 (pp. 3374–3375): sampling decisions affect these quantities only through the shares. It is the Bernoulli case of the platform's general result `balanceTerm_representation`, which needs a parameter-space hypothesis that Bernoulli outputs do not satisfy.
--
--   **Formalization Note** Explicitly, $g$ is defined by $\log\frac g{1-g}=(1-\lambda)\log\frac s{1-s}+\lambda\log\frac t{1-t}$, and then $T=K(g,s)/K(g,t)$ and $G=K(g,s)+\frac{\lambda}{1-\lambda}K(g,t)$. Terms are computed in $[0,\infty]$, as in `balanceSum` and `gammaRate`. The family is the two-point law $(1-\theta)\delta_0+\theta\delta_1$, with $\theta$ clamped to $[0,1]$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 3, pp. 3371-3372, eqs. (10)-(13); Section 4, pp. 3374-3375, discussions of Theorems 3 and 4; Bernoulli family

import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem balanceTerm_representation_bernoulli {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (x y : Fin M) (μx μy : ℝ) (hμy : 0 < μy) (hxy : μy < μx) (hμx : μx < 1) (l0 l1 : ℝ)
    (hl0 : 0 < l0) (hl1 : l1 < 1) :
    ∃ r > 0, ∃ T G : ℝ × ℝ × ℝ → ℝ,
      ContinuousOn T (Icc l0 l1 ×ˢ (Icc (μx - r) (μx + r) ×ˢ Icc (μy - r) (μy + r))) ∧
      ContinuousOn G (Icc l0 l1 ×ˢ (Icc (μx - r) (μx + r) ×ˢ Icc (μy - r) (μy + r))) ∧
      (∀ p ∈ Icc l0 l1 ×ˢ (Icc (μx - r) (μx + r) ×ˢ Icc (μy - r) (μy + r)),
        ∀ l' ∈ Icc l0 l1, p.1 < l' → T p < T (l', p.2.1, p.2.2) ∧ G p < G (l', p.2.1, p.2.2)) ∧
      (∀ p ∈ Icc l0 l1 ×ˢ (Icc (μx - r) (μx + r) ×ˢ Icc (μy - r) (μy + r)), 0 ≤ T p ∧ 0 ≤ G p) ∧
      ∀ (N : Fin M → ℕ) (θ : Fin M → ℝ), θ x ∈ Icc (μx - r) (μx + r) →
        θ y ∈ Icc (μy - r) (μy + r) → (N y : ℝ) / (N x + N y) ∈ Icc l0 l1 →
        rateE Fam x (root Fam N θ x y) (θ x) / rateE Fam y (root Fam N θ x y) (θ y) =
          ENNReal.ofReal (T ((N y : ℝ) / (N x + N y), θ x, θ y)) ∧
        gammaRate Fam N θ x y = ENNReal.ofReal ((N x : ℝ) * G ((N y : ℝ) / (N x + N y), θ x, θ y)) := by sorry

end BOLDSelect.Balance
