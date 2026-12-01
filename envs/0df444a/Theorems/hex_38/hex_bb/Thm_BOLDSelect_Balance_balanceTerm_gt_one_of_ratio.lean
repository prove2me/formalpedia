-- Prove2me | Theorems.hex_38.hex_bb.Thm_BOLDSelect_Balance_balanceTerm_gt_one_of_ratio
-- name    : BOLDSelect.Balance.balanceTerm_gt_one_of_ratio
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T23:35:05.897156+00:00
-- url     : https://prove2.me/theorems/38bb0a1b-666f-59f9-ab0d-eecb3c05f3a2
-- title:
--   A balance term exceeds $1$ when the other sample size dominates
-- statement:
--   Work under the parameter-space convention of the paper and Assumptions 1 and 2. Let $x,y$ be alternatives with distinct true means $\mu_x\ne\mu_y$ in the interiors of $H_x,H_y$. Let $(N^n,\theta^n)$ be a sequence of states with $\theta^n_z\in\Theta_z$ for all $n,z$, and with $\theta^n_x\to\mu_x$ and $\theta^n_y\to\mu_y$. Write $u^n_{x,y}$ for the solution of (10) selected by the algorithm. Then there is $L>0$ such that, for all large $n$,
--
--   $$L\,N^n_x\le N^n_y,\ N^n_y>0\quad\Longrightarrow\quad \frac{I_x(u^n_{x,y};\theta^n_x)}{I_y(u^n_{x,y};\theta^n_y)}>1 .$$
--
--   When $x$ is the current best and $y$ has been sampled far more often than $x$, the term of $y$ in the balance sum (12) is therefore larger than $1$. In the proof of Theorem 2 this shows that an alternative $y\ne x^*$ cannot be sampled while $N^n_y$ is much larger than $N^n_{x^*}$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §3 p. 3372 eqs. (10), (12); §4 p. 3374, Theorem 2

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

theorem balanceTerm_gt_one_of_ratio {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b)
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (x y : Fin M) (hne : μ x ≠ μ y)
    (hμx : μ x ∈ Ioo (a x) (b x)) (hμy : μ y ∈ Ioo (a y) (b y))
    (hθΘ : ∀ n z, θ n z ∈ Θ z)
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 (μ x)))
    (hθy : Tendsto (fun n => θ n y) atTop (𝓝 (μ y))) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop, L * N n x ≤ N n y → 0 < N n y →
      1 < rateE Fam x (root Fam (N n) (θ n) x y) (θ n x) /
        rateE Fam y (root Fam (N n) (θ n) x y) (θ n y) := by sorry

end BOLDSelect.Balance
