-- Prove2me | Theorems.hex_21.hex_80.Thm_BOLDSelect_Balance_balanceSum_gamma
-- name    : BOLDSelect.Balance.balanceSum_gamma
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T04:49:38.277522+00:00
-- url     : https://prove2.me/theorems/2180ce68-bb43-5382-95b8-1364813a7296
-- title:
--   Explicit total balance test (12) for gamma distributions
-- statement:
--   Explicit form of the total balance test (12) of BOLD for gamma sampling distributions with known shapes.
--
--   Fix shapes $k_z>0$, and for $\theta>0$ let $F_z(\theta)$ be the gamma law with shape $k_z$ and mean $\theta$, so that $I_z(u;\theta)=k_z\big(\frac u\theta-1-\log\frac u\theta\big)$ for $u>0$. Let all plug-in means $\theta_z$ be positive. Fix a designated alternative $b$, and suppose $N_b+N_x>0$ for every $x\ne b$. For $x\ne b$ let
--
--   $$
--   U_x=\frac{N_bk_b+N_xk_x}{N_bk_b/\theta_b+N_xk_x/\theta_x}
--   $$
--
--   be the weighted harmonic mean of $\theta_b$ and $\theta_x$; it is the unique solution $u_{b,x}$ of (10). Then the left side of (12) is
--
--   $$
--   \sum_{x\ne b}\frac{I_b(u_{b,x};\theta_b)}{I_x(u_{b,x};\theta_x)}
--   =\sum_{x\ne b}\frac{k_b\big(U_x/\theta_b-1-\log(U_x/\theta_b)\big)}{k_x\big(U_x/\theta_x-1-\log(U_x/\theta_x)\big)} .
--   $$
--
--   The source states that for a non-normal family "one should derive $I_x$ in that setting and obtain an explicit form for (12)–(13)" (p. 3372). Together with the closed form of $\Gamma_{x,y}$ for gamma families, this gives both BOLD decision quantities in closed form.
--
--   **Formalization Note** The sum is `balanceSum`, with ratios computed in $[0,\infty]$ as on the platform.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §3, equations (10) and (12), Figure 1, and the remark on explicit forms of (12)-(13) for other families, p. 3372.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem balanceSum_gamma {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ)
    (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (hθ : ∀ x, 0 < θ x) (b : Fin M)
    (hN : ∀ x, x ≠ b → 0 < N b + N x) (U : Fin M → ℝ)
    (hU : ∀ x, U x = ((N b : ℝ) * k b + (N x : ℝ) * k x) /
      ((N b : ℝ) * k b / θ b + (N x : ℝ) * k x / θ x)) :
    balanceSum Fam N θ b = ∑ x ∈ univ.erase b,
      ENNReal.ofReal (k b * (U x / θ b - 1 - Real.log (U x / θ b))) /
        ENNReal.ofReal (k x * (U x / θ x - 1 - Real.log (U x / θ x))) := by sorry

end BOLDSelect.Balance
