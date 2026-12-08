-- Prove2me | Theorems.hex_12.hex_dd.Thm_BOLDSelect_Balance_gammaRate_lt_of_ne_solution_poisson
-- name    : BOLDSelect.Balance.gammaRate_lt_of_ne_solution_poisson
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:26:19.137768+00:00
-- url     : https://prove2.me/theorems/12dd9dce-69b7-5bde-ab79-abfd21e436ab
-- title:
--   Poisson: the solution of (10) is the strict minimizer behind (11)
-- statement:
--   For Poisson outputs, the solution of (10) is the unique minimizer over the segment between the two sample means. Its value $\Gamma^n_{x,y}$ in (11) is strictly smaller than the weighted rate at any other point of the segment.
--
--   Let every alternative have Poisson outputs, so that $I(u;\theta)=u\log(u/\theta)-u+\theta$ for $u,\theta>0$. Fix two alternatives $x,y$ with sample means $\theta_x,\theta_y>0$ and sample sizes $N_x,N_y$, not both zero. Let $u_{x,y}$ be the solution of (10) and $\Gamma_{x,y}=N_xI_x(u_{x,y};\theta_x)+N_yI_y(u_{x,y};\theta_y)$ the rate (11). For every $v$ between $\theta_x$ and $\theta_y$ with $v\ne u_{x,y}$,
--
--   $$
--   \Gamma_{x,y}\;<\;N_x\,I_x(v;\theta_x)+N_y\,I_y(v;\theta_y).
--   $$
--
--   The paper states (p. 3371) that the infimum in (4) is achieved at a unique $u$. It also defines (11) by evaluating at the solution of (10) rather than by minimizing. This result shows that, for Poisson outputs, the two descriptions agree: (11) is the minimum value of the weighted rate on the segment, and it is attained only at the solution of (10). It is the Poisson case of the platform's general result `gammaRate_lt_of_ne_solution`, which needs a parameter-space hypothesis that Poisson outputs do not satisfy.
--
--   **Formalization Note** $\Gamma_{x,y}$ is `gammaRate Fam N θ x y` in $[0,\infty]$ and the solution of (10) is `root Fam N θ x y`. The family is $\theta\mapsto\mathrm{Poisson}(\theta)$, pushed forward to $\mathbb R$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3371, eq. (4) and the remark that the infimum in (4) is achieved at a unique u; Section 3, p. 3371, eqs. (10)-(11); Poisson family

import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem gammaRate_lt_of_ne_solution_poisson {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hθx : 0 < θ x) (hθy : 0 < θ y)
    (hN : 0 < N x + N y) (v : ℝ) (hv : v ∈ uIcc (θ x) (θ y)) (hvu : v ≠ root Fam N θ x y) :
    gammaRate Fam N θ x y <
      (N x : ℝ≥0∞) * rateE Fam x v (θ x) + (N y : ℝ≥0∞) * rateE Fam y v (θ y) := by sorry

end BOLDSelect.Balance
