-- Prove2me | Theorems.hex_0e.hex_f4.Thm_BOLDSelect_Balance_root_gamma
-- name    : BOLDSelect.Balance.root_gamma
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T16:24:03.505367+00:00
-- url     : https://prove2.me/theorems/0ef4634b-8f11-5f73-a321-648770747b52
-- title:
--   Gamma: explicit solution of the BOLD root equation (10)
-- statement:
--   For gamma sampling distributions, the solution of equation (10) is explicit: it is the weighted harmonic mean of the two sample means.
--
--   Let alternative $z$ have gamma outputs with shape $k_z>0$: the member with mean $\theta>0$ is $\mathrm{Gamma}(k_z,\ \text{rate } k_z/\theta)$. Its rate function is
--   $$I_z(u;\theta)=k_z\Big(\frac u\theta-1-\log\frac u\theta\Big),$$
--   with derivative $D_z(u;\theta)=k_z(1/\theta-1/u)$. Let $N_x,N_y\ge0$ be sample counts with $N_x+N_y>0$, and let $\theta_x,\theta_y>0$ be sample means. Then the BOLD root $u_{x,y}$, the solution in $[\theta_x\wedge\theta_y,\ \theta_x\vee\theta_y]$ of
--   $$N_xD_x(u;\theta_x)+N_yD_y(u;\theta_y)=0,\tag{10}$$
--   is
--   $$u_{x,y}=\frac{N_xk_x+N_yk_y}{N_xk_x/\theta_x+N_yk_y/\theta_y}.$$
--
--   This closed form is what makes the BOLD rule (12)–(13) explicit for gamma outputs, including exponential outputs ($k_z=1$). It also exhibits the scale invariance noted after (10): multiplying both counts by the same factor leaves $u_{x,y}$ unchanged.
--
--   **Formalization Note** `root Fam N θ x y` is the platform's choice of a solution of (10) in `uIcc (θ x) (θ y)`, defaulting to `θ x` if none exists. The theorem shows that a solution exists, so the root is a genuine solution, and that every solution in the interval equals the displayed value.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 3, p. 3371-3372: equation (10) N_x D_x(u) + N_y D_y(u) = 0 and its solution u_{x,y}; explicit forms for other families (p. 3372, Chen and Ryzhov 2019a); gamma family

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem root_gamma {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ) (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hθx : 0 < θ x) (hθy : 0 < θ y)
    (hN : 0 < N x + N y) :
    root Fam N θ x y = ((N x : ℝ) * k x + (N y : ℝ) * k y) /
      ((N x : ℝ) * k x / θ x + (N y : ℝ) * k y / θ y) := by sorry

end BOLDSelect.Balance
