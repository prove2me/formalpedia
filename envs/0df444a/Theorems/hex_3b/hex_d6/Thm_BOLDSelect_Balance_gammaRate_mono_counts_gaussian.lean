-- Prove2me | Theorems.hex_3b.hex_d6.Thm_BOLDSelect_Balance_gammaRate_mono_counts_gaussian
-- name    : BOLDSelect.Balance.gammaRate_mono_counts_gaussian
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:00:32.032033+00:00
-- url     : https://prove2.me/theorems/3bd61646-e4d6-5d9a-9cba-d9d66f7f8523
-- title:
--   Normal: the BOLD rate (11) is monotone in the sample counts
-- statement:
--   For normal outputs with known variances, the BOLD rate (11) is monotone in the sample counts: with the sample means held fixed, adding samples to either alternative never decreases $\Gamma_{x,y}$.
--
--   Let every alternative $z$ have outputs $\mathcal N(\theta,\sigma_z^2)$ with known variance $\sigma_z^2>0$. Fix sample means $\theta_x,\theta_y\in\mathbb R$, and let $N,N'$ be count vectors with $N_x\le N'_x$ and $N_y\le N'_y$. Write
--   $$\Gamma_{x,y}(N)=N_xI_x(u_{x,y};\theta_x)+N_yI_y(u_{x,y};\theta_y),$$
--   where $u_{x,y}=u_{x,y}(N,\theta)$ solves (10) and $I_z(u;\theta)=\frac{(u-\theta)^2}{2\sigma_z^2}$. Then
--   $$\Gamma_{x,y}(N)\le\Gamma_{x,y}(N').$$
--
--   This is the mechanism behind the selection rule (13) (p. 3372): sampling the alternative $x$ with the smallest $\Gamma^n_{x^*,x}$ raises that value, which pushes all $\Gamma^n_{x^*,x}$ to grow at the same rate. The statement covers every count vector, including those with $N_x=0$ or $N_y=0$, and every pair of sample means.
--
--   **Formalization Note** $\Gamma_{x,y}(N)$ is `gammaRate Fam N θ x y` in $[0,\infty]$, computed with the platform's root of (10). The family is $\theta\mapsto$ `gaussianReal θ (s z)`, where $s_z=\sigma_z^2\ne0$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 3, p. 3372: (11) Gamma^n_(x,y) = N^n_x I^n_x(u^n_(x,y)) + N^n_y I^n_y(u^n_(x,y)) and the selection rule (13), which samples the x with the smallest Gamma^n_(x*,x) so that all Gamma^n_(x*,x) grow at the same rate; Normal family with known variances

import Theorems.hex_7b.hex_0a.Thm_BOLDSelect_Balance_gammaRate_mono_counts
import Theorems.hex_86.hex_e6.Thm_BOLDSelect_Balance_rateI_gaussian

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem gammaRate_mono_counts_gaussian {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (N N' : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M)
    (hNx : N x ≤ N' x) (hNy : N y ≤ N' y) :
    gammaRate Fam N θ x y ≤ gammaRate Fam N' θ x y := by sorry

end BOLDSelect.Balance
