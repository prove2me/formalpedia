-- Prove2me | Theorems.hex_1f.hex_6e.Thm_BOLDSelect_Balance_bold_poisson_sample_size_ratio_unbounded_probability_lower_bound
-- name    : BOLDSelect.Balance.bold_poisson_sample_size_ratio_unbounded_probability_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T21:14:19.125966+00:00
-- url     : https://prove2.me/theorems/1f6e97bf-2bdb-52cc-8d3f-29af83d41b13
-- title:
--   Poisson BOLD: with probability at least $e^{-\mu_{x^*}}\prod_{y\ne x^*}(1-e^{-\mu_y})$ some $N^n_y/N^n_{x^*}\to\infty$
-- statement:
--   For Poisson outputs, with probability at least $e^{-\mu_{x^*}}\prod_{y\ne x^*}(1-e^{-\mu_y})$, BOLD's sample sizes are not of the same order: some alternative's sample size grows without bound relative to that of the best alternative.
--
--   Let there be $M>2$ alternatives whose outputs are Poisson with distinct positive means $\mu_x>0$, and let $x^*$ be the unique best alternative. Let $\{W^k_x\}$ be independent observations with $W^k_x\sim\mathrm{Poisson}(\mu_x)$. Let $x^0,x^1,\dots$ be any run of BOLD (Figure 1) on these observations, started from an initial vector $\theta^0$ with all $\theta^0_x>0$, and write $N^n_x$ for the sample counts. Then
--
--   $$
--   \mathbb P\Big(\exists\,y\ne x^*:\ \frac{N^n_y}{N^n_{x^*}}\longrightarrow\infty\Big)\ \ge\ e^{-\mu_{x^*}}\prod_{y\ne x^*}\big(1-e^{-\mu_y}\big).
--   $$
--
--   Theorem 2 of the paper (p. 3374) asserts that under BOLD, almost surely $\limsup_n N^n_x/N^n_y<\infty$ for any two alternatives $x,y$. For the Poisson family this fails on an event of explicit positive probability.
--
--   **Formalization Note** The family is $\theta\mapsto\mathrm{Poisson}(\theta)$ pushed forward to $\mathbb R$, with a Dirac mass at $\theta\le0$. `IsBOLD` allows arbitrary tie-breaking, and no measurability of the decisions is assumed.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, BOLD Figure 1 and conditions (10)-(13), pp. 3371-3372; Section 4: Theorem 1, p. 3374, and Theorem 2 (limsup N^n_x/N^n_y < infinity), p. 3374; Poisson family

import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_poisson_sample_size_ratio_unbounded_probability_lower_bound
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ENNReal.ofReal (Real.exp (-μ xstar) * ∏ y ∈ Finset.univ.erase xstar, (1 - Real.exp (-μ y))) ≤
      P {ω | ∃ y, y ≠ xstar ∧ Tendsto (fun n => (sampleCount (fun m => X m ω) n y : ℝ) /
        (sampleCount (fun m => X m ω) n xstar : ℝ)) atTop atTop} := by sorry

end BOLDSelect.Balance
