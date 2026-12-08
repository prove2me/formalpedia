-- Prove2me | Theorems.hex_19.hex_78.Thm_BOLDSelect_Balance_gammaRate_tendsto_top_poisson
-- name    : BOLDSelect.Balance.gammaRate_tendsto_top_poisson
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T16:56:38.993477+00:00
-- url     : https://prove2.me/theorems/19781e93-d859-53cf-a3ef-5aaa44f38e1b
-- title:
--   Poisson: the BOLD rate (11) tends to infinity
-- statement:
--   For Poisson outputs, the BOLD rate (11) grows without bound once two alternatives are sampled infinitely often and their sample means settle at different values.
--
--   Let every alternative have Poisson outputs. Consider two alternatives $x,y$ along a sequence of times $n$, with sample counts $N^n_x,N^n_y$ and sample means $\theta^n_x,\theta^n_y$, and with the BOLD root $u^n_{x,y}$ of (10). Suppose:
--
--   1. $N^n_x\to\infty$ and $N^n_y\to\infty$;
--   2. $\theta^n_x\to\mu_x$ and $\theta^n_y\to\mu_y$, where $\mu_x,\mu_y>0$ and $\mu_x\ne\mu_y$.
--
--   Then
--   $$\Gamma^n_{x,y}=N^n_xI_x(u^n_{x,y};\theta^n_x)+N^n_yI_y(u^n_{x,y};\theta^n_y)\longrightarrow\infty .$$
--
--   This makes precise, for Poisson outputs, the intuition on p. 3372 that "(11) suggests that $\Gamma^n_{x^*,x}$ will also increase to infinity". That growth is what the selection rule (13) balances across suboptimal alternatives.
--
--   **Formalization Note** $\Gamma^n_{x,y}$ is `gammaRate Fam (N n) (θ n) x y` in $[0,\infty]$, and convergence is to $\top$. The family is $\theta\mapsto\mathrm{Poisson}(\theta)$ pushed forward to $\mathbb R$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 3, p. 3372: (11) Gamma^n_(x,y) = N^n_x I^n_x(u^n_(x,y)) + N^n_y I^n_y(u^n_(x,y)) and the remark that Gamma^n_(x*,x) increases to infinity when all N^n_x -> infinity; Section 4, p. 3373 (Assumption 1); Poisson family

import Theorems.hex_80.hex_12.Thm_BOLDSelect_Balance_gammaRate_tendsto_top
import Theorems.hex_d5.hex_fd.Thm_BOLDSelect_Balance_assumptions_poisson
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem gammaRate_tendsto_top_poisson {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (x y : Fin M) (μx μy : ℝ) (hne : μx ≠ μy)
    (hμx : 0 < μx) (hμy : 0 < μy)
    (hNx : Tendsto (fun n => N n x) atTop atTop) (hNy : Tendsto (fun n => N n y) atTop atTop)
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 μx)) (hθy : Tendsto (fun n => θ n y) atTop (𝓝 μy)) :
    Tendsto (fun n => gammaRate Fam (N n) (θ n) x y) atTop (𝓝 ⊤) := by sorry

end BOLDSelect.Balance
