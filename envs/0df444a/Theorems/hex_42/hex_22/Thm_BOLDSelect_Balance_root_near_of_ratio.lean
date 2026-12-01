-- Prove2me | Theorems.hex_42.hex_22.Thm_BOLDSelect_Balance_root_near_of_ratio
-- name    : BOLDSelect.Balance.root_near_of_ratio
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T23:25:28.325633+00:00
-- url     : https://prove2.me/theorems/42224dc9-f3f2-562b-a8a9-920e6ce9f723
-- title:
--   When $N_y\gg N_x$ the solution of (10) is near $\theta_y$
-- statement:
--   Work under the parameter-space convention of the paper and Assumptions 1 and 2. Let $x,y$ be alternatives with distinct true means $\mu_x\neq\mu_y$, lying in the interiors of $H_x$ and $H_y$. Let $\theta^n$ be a sequence of parameter vectors with
--
--   $$\theta^n_x\to\mu_x,\qquad \theta^n_y\to\mu_y .$$
--
--   Then for every $\varepsilon>0$ there is $L>0$ such that, for all large $n$, the following holds. Let $A,B\in\mathbb N$ with $B>0$ and $L\,A\le B$, and let $u$ between $\theta^n_x$ and $\theta^n_y$ solve (10),
--
--   $$A\,D_x(u;\theta^n_x)+B\,D_y(u;\theta^n_y)=0 .$$
--
--   Then $|u-\theta^n_y|\le\varepsilon$.
--
--   In words: if the sample size of $y$ dominates that of $x$ by a large enough factor, the point solving the first-order condition (10) is pulled to within $\varepsilon$ of the sample mean of $y$, uniformly in the plug-in parameters near the true means. This is the basic estimate behind Theorem 2 (sample sizes of the same order), since it controls the balance terms in (12) when one sample size dominates another.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §3 p. 3372 eq. (10); §4 p. 3373 Assumptions 1-2; used for Theorem 2 (p. 3374)

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

theorem root_near_of_ratio {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (θ : ℕ → Fin M → ℝ) (x y : Fin M)
    (hne : μ x ≠ μ y) (hμx : μ x ∈ Ioo (a x) (b x)) (hμy : μ y ∈ Ioo (a y) (b y))
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 (μ x)))
    (hθy : Tendsto (fun n => θ n y) atTop (𝓝 (μ y))) (ε : ℝ) (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop, ∀ (A B : ℕ) (u : ℝ), u ∈ uIcc (θ n x) (θ n y) →
      (A : ℝ) * rateD Fam x u (θ n x) + (B : ℝ) * rateD Fam y u (θ n y) = 0 →
      L * A ≤ B → 0 < B → |u - θ n y| ≤ ε := by sorry

end BOLDSelect.Balance
