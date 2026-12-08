-- Prove2me | Theorems.hex_0b.hex_f1.Thm_BOLDSelect_Balance_bold_learns_bernoulli_optimal_allocation_on_consistency
-- name    : BOLDSelect.Balance.bold_learns_bernoulli_optimal_allocation_on_consistency
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T20:06:41.785153+00:00
-- url     : https://prove2.me/theorems/0bf1ca5b-86dc-54b8-8811-41360e9f5443
-- title:
--   Bernoulli BOLD learns the optimal allocation on the consistency event
-- statement:
--   For Bernoulli outputs, BOLD learns the optimal static allocation on the event that it is consistent: almost surely, if every alternative is sampled infinitely often, then the sampling proportions converge to the optimal allocation.
--
--   Let there be $M>2$ alternatives with Bernoulli outputs of distinct means $\mu_x\in(0,1)$ and a unique best alternative $x^*$. Let $\{W^k_x\}$ be independent observations with $W^k_x\sim\mathrm{Bernoulli}(\mu_x)$. Let $x^0,x^1,\dots$ be any run of BOLD (Figure 1) on these observations from an arbitrary initial vector $\theta^0$, with sample counts $N^n_x$. For an allocation $\beta$ in the simplex, write
--
--   $$
--   G_x(\beta)=\inf_{v\in[\mu_x,\mu_{x^*}]}\Big(\beta_{x^*}I_{x^*}(v;\mu_{x^*})+\beta_xI_x(v;\mu_x)\Big),
--   \qquad I_x(v;\theta)=v\log\frac v\theta+(1-v)\log\frac{1-v}{1-\theta} ,
--   $$
--
--   for the pairwise rate (4). Almost surely, on the event $\{N^n_x\to\infty\ \text{for all } x\}$ there is an allocation $\alpha$ with the following properties:
--
--   1. $\alpha_x>0$ for all $x$ and $\sum_x\alpha_x=1$;
--   2. $\alpha$ is optimal for the static problem (2): for every allocation $\beta$ and every $x\neq x^*$ there is $y\neq x^*$ with $G_y(\beta)\le G_x(\alpha)$, so that $\min_{y\ne x^*}G_y(\beta)\le\min_{x\neq x^*}G_x(\alpha)$;
--   3. for every $x$,
--   $$
--   \frac{N^n_x}{n}\ \longrightarrow\ \alpha_x .
--   $$
--
--   Since the optimal allocation for Bernoulli outputs is unique (`bernoulli_optimal_allocation_unique`), $\alpha$ does not depend on the sample path. This is the conclusion that the paper draws from Theorems 1–4 ("BOLD asymptotically learns the solution of (5)–(6)"), established here for Bernoulli outputs on the consistency event. Consistency itself is not automatic for Bernoulli outputs: an alternative whose sample mean hits $0$ is never resampled (`bold_bernoulli_never_resamples_zero_mean`, `bold_bernoulli_inconsistent_of_zero_mean`).
--
--   **Formalization Note** The family is $\theta\mapsto(1-\bar\theta)\delta_0+\bar\theta\delta_1$ with $\bar\theta=\max(0,\min(1,\theta))$, and rates are `ℝ≥0∞`-valued. The observations are an `ObsArray` with laws `Fam x (μ x)`, and `X · ω` is a BOLD run for every $\omega$, with arbitrary tie-breaking.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 3: static problem (2), pairwise rate (4), optimality conditions (5)-(6), pp. 3370-3371; Section 4: Theorems 2-4 and the concluding claim that BOLD learns the solution of (5)-(6), pp. 3374-3375; Bernoulli family (Assumption 3 remark, p. 3374)

import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_learns_bernoulli_optimal_allocation_on_consistency
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x ∧ μ x < 1)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∀ᵐ ω ∂P, (∀ x : Fin M, Tendsto (fun n => sampleCount (fun m => X m ω) n x) atTop atTop) →
      ∃ α : Fin M → ℝ, (∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧
        (∀ β : Fin M → ℝ, (∀ x, 0 ≤ β x) → ∑ x, β x = 1 → ∀ x, x ≠ xstar → ∃ y, y ≠ xstar ∧
          (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
            ENNReal.ofReal (β y) * rateE Fam y v (μ y)) ≤
          (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
            ENNReal.ofReal (α x) * rateE Fam x v (μ x))) ∧
        ∀ x : Fin M,
          Tendsto (fun n => (sampleCount (fun m => X m ω) n x : ℝ) / n) atTop (𝓝 (α x)) := by sorry

end BOLDSelect.Balance
