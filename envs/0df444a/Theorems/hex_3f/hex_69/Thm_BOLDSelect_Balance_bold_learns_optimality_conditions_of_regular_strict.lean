-- Prove2me | Theorems.hex_3f.hex_69.Thm_BOLDSelect_Balance_bold_learns_optimality_conditions_of_regular_strict
-- name    : BOLDSelect.Balance.bold_learns_optimality_conditions_of_regular_strict
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T01:52:05.701648+00:00
-- url     : https://prove2.me/theorems/3f697ae9-e114-5573-89a8-fb53bdda7880
-- title:
--   BOLD learns the optimality conditions (Theorems 3 and 4) for strictly convex, non-degenerate rate functions
-- statement:
--   This is the main result of §4 (BOLD learns the solution of the optimality conditions (5)-(6) with probability one), Theorems 3 and 4 jointly, under two added regularity hypotheses on the rate functions.
--
--   Let Assumptions 1-3 hold. Let the observations $W^k_x$ be independent with laws $F_x$ of mean $\mu_x$, where the means are distinct, interior to $H_x$, and $x^*$ is the best alternative. Let $(x^n)$ be any run of BOLD (Figure 1). Assume in addition:
--
--   1. **local non-degeneracy:** for every alternative $x$ and every $q\in\Theta_x$ there are $\rho,\kappa>0$ and $L$ such that
--   $$
--   \kappa\,|v-\theta|\le|D_x(v;\theta)|\le L\,|v-\theta|\qquad(|\theta-q|<\rho,\ |v-q|<\rho);
--   $$
--   2. **strict convexity:** for every $z$ and $q\in\Theta_z$, $u\mapsto D_z(u;q)$ is strictly increasing on the effective domain, so the solution $u^n_{x,y}$ of (10) is unique (as asserted on p. 3371).
--
--   Then, almost surely,
--   $$
--   \sum_{x\neq x^*}\frac{I_{x^*}(u^n_{x^*,x};\theta^n_{x^*})}{I_x(u^n_{x^*,x};\theta^n_x)}\longrightarrow1
--   \qquad\text{and}\qquad
--   \frac{\Gamma^n_{x^*,y}}{\Gamma^n_{x^*,z}}\longrightarrow1\quad(y,z\neq x^*).
--   $$
--
--   Both hypotheses hold, e.g., for normal and Bernoulli families. Without strict convexity the solution of (10) need not be unique, and the total balance statement can fail (see the mission discussion). Assumption 4 is not needed.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, Theorems 3 and 4, pp. 3374-3375 (main result: BOLD learns (5)-(6) with probability 1, p. 3373). Local non-degeneracy and strict convexity are added hypotheses (not in the source).

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace BOLDSelect.Balance

theorem bold_learns_optimality_conditions_of_regular_strict
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (a b : Fin M → ℝ) (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (Θ : Fin M → Set ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (hA3 : Assumption3 Fam)
    (hReg : ∀ x, ∀ q ∈ Θ x, ∃ ρ > 0, ∃ κ > 0, ∃ L : ℝ, ∀ θ v : ℝ, |θ - q| < ρ → |v - q| < ρ →
      κ * |v - θ| ≤ |rateD Fam x v θ| ∧ |rateD Fam x v θ| ≤ L * |v - θ|)
    (hS : ∀ z, ∀ q ∈ Θ z, ∀ u v, (u, q) ∈ effDom Fam z → (v, q) ∈ effDom Fam z → u < v →
      rateD Fam z u q < rateD Fam z v q)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, θ0 x ∈ Θ x) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n => balanceSum Fam
        (sampleCount (fun m => X m ω) n)
        (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) xstar) atTop (𝓝 1) ∧
      ∀ y z : Fin M, y ≠ xstar → z ≠ xstar →
        Tendsto (fun n =>
        gammaRate Fam (sampleCount (fun m => X m ω) n)
          (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) xstar y /
        gammaRate Fam (sampleCount (fun m => X m ω) n)
          (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) xstar z) atTop (𝓝 1) := by sorry

end BOLDSelect.Balance
