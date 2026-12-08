-- Prove2me | Theorems.hex_16.hex_61.Thm_BOLDSelect_Balance_bold_expected_allocation_tendsto_optimal_of_atomless_strict
-- name    : BOLDSelect.Balance.bold_expected_allocation_tendsto_optimal_of_atomless_strict
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T21:07:45.7528+00:00
-- url     : https://prove2.me/theorems/1661bdd7-215f-59ae-8a57-cb11b9658b15
-- title:
--   BOLD under Assumptions 1–3, atomless outputs: expected sampling proportions converge to an optimal allocation
-- statement:
--   Under Assumptions 1–3, for atomless sampling distributions with strictly monotone rate derivatives and generic initial means, the expected fraction of the budget that BOLD allocates to each alternative converges to an optimal allocation of problem (2).
--
--   Let the sampling family satisfy the parameter-space convention with compact sets $H_x=[a_x,b_x]$ containing the true means $\mu_x$ in their interiors, together with Assumptions 1–3 (pp. 3373–3374). Assume also that:
--
--   1. every $F_x(\mu_x)$ is atomless;
--   2. $u\mapsto D_z(u;q)$ is strictly increasing on the effective domain, for every admissible $q$;
--   3. the initial means satisfy $\theta^0_x\in\Theta_x$ and $\theta^0_y\ne\mu_x$ for $x\ne y$.
--
--   Let the means be distinct with unique best alternative $x^*$. Let $x^0,x^1,\dots$ be any measurable run of BOLD (Figure 1), and write $N^n_x$ for the sample counts. Then there is an allocation $\alpha$ with $\alpha_x>0$ and $\sum_x\alpha_x=1$ that is optimal for problem (2): for every allocation $\beta\ge0$ with $\sum_x\beta_x=1$,
--
--   $$
--   \min_{y\ne x^*}G_y(\beta)\ \le\ \min_{x\ne x^*}G_x(\alpha),\qquad G_x(\alpha)=\inf_{v\in[\mu_x,\mu_{x^*}]}\big(\alpha_{x^*}I_{x^*}(v;\mu_{x^*})+\alpha_xI_x(v;\mu_x)\big),
--   $$
--
--   where $G_x$ is the pairwise rate (4). Moreover, for every alternative $x$,
--
--   $$
--   \lim_{n\to\infty}\mathbb E\Big[\frac{N^n_x}{n}\Big]=\alpha_x .
--   $$
--
--   This is the expectation form of the paper's main conclusion, that BOLD learns the optimal allocation with probability 1 (Section 4, p. 3373), under hypotheses for which that conclusion has been established.
--
--   **Formalization Note** The atomless hypothesis is `Fam x (μ x) {c} = 0` for every point $c$. Strict monotonicity of $D_z$ replaces Assumption 4. The decisions `X n` are assumed measurable.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, problem (2), p. 3370; pairwise rate (4), p. 3371; BOLD Figure 1, p. 3372; Section 4: Assumptions 1-3 and 'BOLD learns the solution to (5)-(6), with probability 1', pp. 3373-3374

import Mathlib
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_expected_allocation_tendsto_optimal_of_atomless_strict
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (a b : Fin M → ℝ) (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (Θ : Fin M → Set ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (hA3 : Assumption3 Fam)
    (hatom : ∀ x c, Fam x (μ x) {c} = 0)
    (hS : ∀ z, ∀ q ∈ Θ z, ∀ u v, (u, q) ∈ effDom Fam z → (v, q) ∈ effDom Fam z → u < v →
      rateD Fam z u q < rateD Fam z v q)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, θ0 x ∈ Θ x) (hθ0' : ∀ x y, x ≠ y → θ0 y ≠ μ x)
    (X : ℕ → Ω → Fin M) (hXm : ∀ n, Measurable (X n))
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∃ α : Fin M → ℝ, (∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧
      (∀ β : Fin M → ℝ, (∀ x, 0 ≤ β x) → ∑ x, β x = 1 → ∀ x, x ≠ xstar → ∃ y, y ≠ xstar ∧
        (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (β y) * rateE Fam y v (μ y)) ≤
        (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (α x) * rateE Fam x v (μ x))) ∧
      ∀ x : Fin M,
        Tendsto (fun n => ∫ ω, (sampleCount (fun m => X m ω) n x : ℝ) / n ∂P) atTop
          (𝓝 (α x)) := by sorry

end BOLDSelect.Balance
