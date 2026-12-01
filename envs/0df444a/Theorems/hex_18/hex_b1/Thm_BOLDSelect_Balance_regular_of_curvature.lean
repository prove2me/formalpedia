-- Prove2me | Theorems.hex_18.hex_b1.Thm_BOLDSelect_Balance_regular_of_curvature
-- name    : BOLDSelect.Balance.regular_of_curvature
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T02:39:02.778587+00:00
-- url     : https://prove2.me/theorems/18b14783-1622-56dd-9717-a79dab828bdf
-- title:
--   Local non-degeneracy of $D_x$ from positive continuous curvature
-- statement:
--   This shows that the local non-degeneracy condition used in the corrected versions of Theorems 1–4 follows from a positive, continuous curvature of the rate function on the diagonal.
--
--   Assume the standing parameter-space convention, and fix an alternative $x$. Suppose that $u\mapsto D_x(u;\theta)$ is differentiable on the effective domain, with derivative
--
--   $$
--   D_x'(u;\theta)=\frac{\partial^2}{\partial u^2}I_x(u;\theta)\qquad(\theta\in\Theta_x,\ (u,\theta)\in\operatorname{dom}),
--   $$
--
--   that $(u,\theta)\mapsto D_x'(u;\theta)$ is continuous at every diagonal point $(q,q)$ with $q\in\Theta_x$, and that $D_x'(q;q)>0$ there. Then for every $q\in\Theta_x$ there are $\rho,\kappa>0$ and $L$ such that
--
--   $$
--   \kappa\,|v-\theta|\le|D_x(v;\theta)|\le L\,|v-\theta|\qquad\text{whenever }|\theta-q|<\rho,\ |v-q|<\rho .
--   $$
--
--   For a family with finite moment generating function near $0$, the curvature at the mean is $D_x'(\theta;\theta)=1/\operatorname{Var}F_x(\theta)>0$. So the non-degeneracy hypothesis of the corrected theorems reduces to continuity of this curvature, a smoothness condition in the spirit of Assumption 4 (p. 3374). Without it, Assumptions 1–3 allow rates that vanish to arbitrarily high order on the diagonal. That is exactly the degenerate situation (a frozen sample mean equal to another alternative's true mean) which Assumption 3 is meant to handle (p. 3374).
--
--   **Formalization Note** The curvature is an arbitrary function `D2 : ℝ → ℝ → ℝ` with `HasDerivAt (fun v => rateD Fam x v θ) (D2 u θ) u` on the effective domain; the conclusion is the hypothesis `hReg` (for this `x`) of the corrected theorems.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, Assumptions 1-4 and the discussion of Assumption 3, pp. 3373-3374. Supporting lemma for the corrected statements (local non-degeneracy is an added hypothesis, not in the source).

import Mathlib
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

theorem regular_of_curvature {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ) (Θ : Fin M → Set ℝ)
    (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b) (x : Fin M) (D2 : ℝ → ℝ → ℝ)
    (hD2 : ∀ θ ∈ Θ x, ∀ u, (u, θ) ∈ effDom Fam x →
      HasDerivAt (fun v => rateD Fam x v θ) (D2 u θ) u)
    (hcont : ∀ q ∈ Θ x, ContinuousAt (fun p : ℝ × ℝ => D2 p.1 p.2) (q, q))
    (hpos : ∀ q ∈ Θ x, 0 < D2 q q) :
    ∀ q ∈ Θ x, ∃ ρ > 0, ∃ κ > 0, ∃ L : ℝ, ∀ θ v : ℝ, |θ - q| < ρ → |v - q| < ρ →
      κ * |v - θ| ≤ |rateD Fam x v θ| ∧ |rateD Fam x v θ| ≤ L * |v - θ| := by sorry

end BOLDSelect.Balance
