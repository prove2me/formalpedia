-- Prove2me | Theorems.hex_0d.hex_11.Thm_BOLDSelect_Balance_balanceTerm_strict_gap
-- name    : BOLDSelect.Balance.balanceTerm_strict_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T01:06:12.279166+00:00
-- url     : https://prove2.me/theorems/0d11269d-0d6c-5669-96e8-fdff71d7e7c8
-- title:
--   Quantitative strict monotonicity of the balance term in the sample share
-- statement:
--   Let $x$ and $y$ be two alternatives with $\mu_y<\mu_x$, both means interior to their intervals $H_x,H_y$, and let Assumption 2 hold. Assume moreover that every $u\mapsto D_z(u;q)$ is strictly increasing on the effective domain ($q\in\Theta_z$), i.e. the rate functions are strictly convex, so that the solution $u_{x,y}$ of (10) is unique. Fix $0<\lambda_0\le\lambda_1<1$.
--
--   For sample sizes $N$ write $\lambda(N)=N_y/(N_x+N_y)$ for the share of $y$, and
--   $$
--   T(N,\theta)=\frac{I_x(u_{x,y};\theta_x)}{I_y(u_{x,y};\theta_y)}
--   $$
--   for the corresponding term of (12) with $b=x$.
--
--   Then there is $r>0$ such that, for every $\delta>0$, there is $\eta>0$ with the following property. Let $N,N'$ have shares $\lambda(N),\lambda(N')\in[\lambda_0,\lambda_1]$, let $|\theta_x-\mu_x|\le r$ and $|\theta_y-\mu_y|\le r$, and suppose
--   $$
--   \lambda(N')\ge\lambda(N)+\delta .
--   $$
--   Then
--   $$
--   T(N',\theta)\ \ge\ T(N,\theta)+\eta .
--   $$
--
--   This is a quantitative form of the strict monotonicity of the balance term in the sample shares. Giving $y$ a definite larger share relative to $x$ moves the solution of (10) a definite distance toward $\theta_y$ and raises the ratio by a definite amount. The paper's discussion of Theorems 3 and 4 uses this to show that long runs without sampling a particular alternative push $\Delta^n$ away from its limit.
--
--   **Formalization Note** Terms are computed in $[0,\infty]$ as in `balanceSum`; in the region they are finite and the denominator is positive.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §3 eq. (10)-(12), pp. 3371-3372 (uniqueness asserted p. 3371); §4 discussions of Theorems 3 and 4, pp. 3374-3375

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

theorem balanceTerm_strict_gap {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA2 : Assumption2 Fam a b)
    (hS : ∀ z, ∀ q ∈ Θ z, ∀ u v, (u, q) ∈ effDom Fam z → (v, q) ∈ effDom Fam z → u < v →
      rateD Fam z u q < rateD Fam z v q)
    (x y : Fin M) (hxy : μ y < μ x) (hμx : μ x ∈ Ioo (a x) (b x))
    (hμy : μ y ∈ Ioo (a y) (b y)) (l0 l1 : ℝ) (hl0 : 0 < l0) (hl1 : l1 < 1) :
    ∃ r > 0, ∀ δ > 0, ∃ η > 0, ∀ (N N' : Fin M → ℕ) (θ : Fin M → ℝ),
      θ x ∈ Icc (μ x - r) (μ x + r) → θ y ∈ Icc (μ y - r) (μ y + r) →
      (N y : ℝ) / (N x + N y) ∈ Icc l0 l1 → (N' y : ℝ) / (N' x + N' y) ∈ Icc l0 l1 →
      (N y : ℝ) / (N x + N y) + δ ≤ (N' y : ℝ) / (N' x + N' y) →
      rateE Fam x (root Fam N θ x y) (θ x) / rateE Fam y (root Fam N θ x y) (θ y) +
          ENNReal.ofReal η ≤
        rateE Fam x (root Fam N' θ x y) (θ x) / rateE Fam y (root Fam N' θ x y) (θ y) := by sorry

end BOLDSelect.Balance
