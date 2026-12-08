-- Prove2me | Theorems.hex_0b.hex_d3.Thm_BOLDSelect_Balance_gammaRate_mono_counts_bernoulli
-- name    : BOLDSelect.Balance.gammaRate_mono_counts_bernoulli
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T17:01:58.677357+00:00
-- url     : https://prove2.me/theorems/0bd3a937-d81f-5ca5-bd5f-67e74d72054c
-- title:
--   Bernoulli: the BOLD rate (11) is monotone in the sample counts
-- statement:
--   For Bernoulli outputs, the BOLD rate (11) is monotone in the sample counts: with the sample means held fixed, adding samples to either alternative never decreases $\Gamma_{x,y}$.
--
--   Let every alternative have Bernoulli outputs. Fix sample means $\theta_x,\theta_y\in(0,1)$, and let $N,N'$ be count vectors with $N_x\le N'_x$ and $N_y\le N'_y$. Write
--   $$\Gamma_{x,y}(N)=N_xI_x(u_{x,y};\theta_x)+N_yI_y(u_{x,y};\theta_y),$$
--   where $u_{x,y}=u_{x,y}(N,\theta)$ solves (10) and $I_z(u;\theta)=u\log\frac u\theta+(1-u)\log\frac{1-u}{1-\theta}$. Then
--   $$\Gamma_{x,y}(N)\le\Gamma_{x,y}(N').$$
--
--   This is the mechanism behind the selection rule (13) (p. 3372): sampling the alternative $x$ with the smallest $\Gamma^n_{x^*,x}$ raises that value, which pushes all $\Gamma^n_{x^*,x}$ to grow at the same rate. The platform's general monotonicity result needs the family's mean and effective-domain properties. Here they are checked for Bernoulli outputs, the paper's motivating discrete example (pp. 3372–3373).
--
--   **Formalization Note** $\Gamma_{x,y}(N)$ is `gammaRate Fam N θ x y` in $[0,\infty]$, computed with the platform's root of (10). The family is $\theta\mapsto(1-\theta)\delta_0+\theta\delta_1$ with $\theta$ clamped to $[0,1]$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 3, p. 3372: (11) Gamma^n_(x,y) = N^n_x I^n_x(u^n_(x,y)) + N^n_y I^n_y(u^n_(x,y)) and the selection rule (13), which samples the x with the smallest Gamma^n_(x*,x) so that all Gamma^n_(x*,x) grow at the same rate; Bernoulli family

import Theorems.hex_7b.hex_0a.Thm_BOLDSelect_Balance_gammaRate_mono_counts
import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem gammaRate_mono_counts_bernoulli {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (N N' : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M)
    (hθx : 0 < θ x ∧ θ x < 1) (hθy : 0 < θ y ∧ θ y < 1)
    (hNx : N x ≤ N' x) (hNy : N y ≤ N' y) :
    gammaRate Fam N θ x y ≤ gammaRate Fam N' θ x y := by sorry

end BOLDSelect.Balance
