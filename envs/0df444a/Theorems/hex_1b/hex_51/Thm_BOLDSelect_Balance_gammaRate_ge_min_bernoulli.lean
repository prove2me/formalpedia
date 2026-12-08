-- Prove2me | Theorems.hex_1b.hex_51.Thm_BOLDSelect_Balance_gammaRate_ge_min_bernoulli
-- name    : BOLDSelect.Balance.gammaRate_ge_min_bernoulli
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:17:25.302102+00:00
-- url     : https://prove2.me/theorems/1b5142ec-5b2e-5c4a-a98a-33612b5823f8
-- title:
--   Bernoulli: the BOLD rate (11) is at least a constant times $\min(N_x,N_y)$
-- statement:
--   For Bernoulli outputs, the BOLD rate $\Gamma^n_{x,y}$ grows at least linearly in $\min\{N^n_x,N^n_y\}$ once the sample means settle at distinct values.
--
--   Let every alternative have Bernoulli outputs. Consider two alternatives $x,y$ along a sequence of times $n$, with arbitrary sample counts $N^n_x,N^n_y$, and sample means $\theta^n_x\to\mu_x$ and $\theta^n_y\to\mu_y$, where $\mu_x,\mu_y\in(0,1)$ and $\mu_x\ne\mu_y$. Then there is a constant $c>0$ such that, for all large $n$,
--   $$c\,\min\{N^n_x,N^n_y\}\le\Gamma^n_{x,y}=N^n_xI_x(u^n_{x,y};\theta^n_x)+N^n_yI_y(u^n_{x,y};\theta^n_y).$$
--
--   This is the lower half of the comparison $\Gamma^n_{x,y}\asymp\min\{N^n_x,N^n_y\}$, which is used for Theorem 2 (p. 3374) together with the selection rule (13). It is the Bernoulli case of the platform's general result `gammaRate_ge_min`, obtained from Assumption 1 for Bernoulli outputs.
--
--   **Formalization Note** $\Gamma^n_{x,y}$ is `gammaRate Fam (N n) (θ n) x y` in $[0,\infty]$, and the left side is `ENNReal.ofReal c * (min (N n x) (N n y) : ℕ)`. The family is $\theta\mapsto(1-\bar\theta)\delta_0+\bar\theta\delta_1$ with $\bar\theta$ the clamp of $\theta$ to $[0,1]$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 3, p. 3372, eqs. (11), (13); Section 4, p. 3374, Theorem 2 (lower half of Gamma^n_(x,y) ~ min(N^n_x, N^n_y)); Bernoulli family

import Theorems.hex_28.hex_33.Thm_BOLDSelect_Balance_gammaRate_ge_min
import Theorems.hex_30.hex_3b.Thm_BOLDSelect_Balance_assumption1_bernoulli

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem gammaRate_ge_min_bernoulli {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (x y : Fin M) (μx μy : ℝ) (hμx : 0 < μx ∧ μx < 1)
    (hμy : 0 < μy ∧ μy < 1) (hne : μx ≠ μy)
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 μx))
    (hθy : Tendsto (fun n => θ n y) atTop (𝓝 μy)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ENNReal.ofReal c * (min (N n x) (N n y) : ℕ) ≤ gammaRate Fam (N n) (θ n) x y := by sorry

end BOLDSelect.Balance
