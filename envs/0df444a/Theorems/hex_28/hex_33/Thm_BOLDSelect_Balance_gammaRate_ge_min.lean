-- Prove2me | Theorems.hex_28.hex_33.Thm_BOLDSelect_Balance_gammaRate_ge_min
-- name    : BOLDSelect.Balance.gammaRate_ge_min
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T23:35:06.565782+00:00
-- url     : https://prove2.me/theorems/2833a949-ec10-5b7d-8a71-8628bde67393
-- title:
--   $\Gamma_{x,y}\ge c\,\min(N_x,N_y)$
-- statement:
--   Assume Assumption 1 of the paper. Let $x,y$ be alternatives with distinct true means $\mu_x\ne\mu_y$ in the interiors of $H_x,H_y$, and let $(N^n,\theta^n)$ be a sequence of states with $\theta^n_x\to\mu_x$ and $\theta^n_y\to\mu_y$. Then there is $c>0$ such that, for all large $n$,
--
--   $$\Gamma^n_{x,y}=N^n_x\,I_x(u^n_{x,y};\theta^n_x)+N^n_y\,I_y(u^n_{x,y};\theta^n_y)\ \ge\ c\,\min\{N^n_x,N^n_y\}.$$
--
--   Together with the companion upper bound $\Gamma^n_{x,y}\le C\,N^n_y$, this shows that the quantity minimised in (13) is comparable to the smaller of the two sample sizes. This drives the comparison of sample sizes of suboptimal alternatives in Theorem 2.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §3 p. 3372 eq. (11), (13); §4 p. 3374, Theorem 2

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

theorem gammaRate_ge_min {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (μ : Fin M → ℝ)
    (a b : Fin M → ℝ) (hA1 : Assumption1 Fam a b)
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (x y : Fin M) (hne : μ x ≠ μ y)
    (hμx : μ x ∈ Ioo (a x) (b x)) (hμy : μ y ∈ Ioo (a y) (b y))
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 (μ x)))
    (hθy : Tendsto (fun n => θ n y) atTop (𝓝 (μ y))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ENNReal.ofReal c * (min (N n x) (N n y) : ℕ) ≤ gammaRate Fam (N n) (θ n) x y := by sorry

end BOLDSelect.Balance
