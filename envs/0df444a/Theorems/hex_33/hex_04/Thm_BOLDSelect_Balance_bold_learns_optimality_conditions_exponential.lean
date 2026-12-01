-- Prove2me | Theorems.hex_33.hex_04.Thm_BOLDSelect_Balance_bold_learns_optimality_conditions_exponential
-- name    : BOLDSelect.Balance.bold_learns_optimality_conditions_exponential
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T03:59:36.908688+00:00
-- url     : https://prove2.me/theorems/33047fd0-5de0-5b14-9df0-a475beee33a3
-- title:
--   BOLD learns the optimality conditions for exponential distributions
-- statement:
--   For exponential sampling distributions, BOLD learns the large-deviations optimality conditions: almost surely, the total balance condition (Theorem 3 of the source) and the individual balance conditions (Theorem 4) hold in the limit.
--
--   Let $M>2$ alternatives have exponential sampling distributions with distinct means $\mu_x>0$, and let $x^*$ be the alternative with the largest mean. Write $F_x(\theta)$ for the exponential law with mean $\theta$; outside the parameter space, for $\theta\le0$, the member is the point mass at $\theta$. Run the BOLD algorithm of Figure 1 with positive initial estimates $\theta^0_x>0$ on independent samples $W^k_x\sim F_x(\mu_x)$. The rate function is $I_x(u;\theta)=\frac u\theta-1-\log\frac u\theta$. Write $N^n_x$ for the sample counts and $\theta^n_x$ for the sample means at time $n$. Then, almost surely,
--
--   $$
--   \lim_{n\to\infty}\sum_{x\ne x^*}\frac{I_{x^*}(u^n_{x^*,x};\theta^n_{x^*})}{I_x(u^n_{x^*,x};\theta^n_x)}=1
--   \qquad\text{and}\qquad
--   \lim_{n\to\infty}\frac{\Gamma^n_{x^*,y}}{\Gamma^n_{x^*,z}}=1\quad\text{for all }y,z\ne x^*,
--   $$
--
--   where $u^n_{x^*,x}$ solves (10) and $\Gamma^n_{x^*,x}$ is defined in (11).
--
--   This is the conclusion of the mission's main theorem (Theorems 3 and 4 of the source) for exponential sampling distributions. No assumption is needed beyond positivity and distinctness of the means. The source states that its assumptions "can be shown to hold on a variety of useful output distributions" (p. 3373), and that BOLD adapts to any family whose rate function is available in closed form (p. 3372). The exponential family is, after the normal, a second family for which the conclusion is fully proved.
--
--   **Formalization Note** The family is `Fam x θ = if 0 < θ then expMeasure θ⁻¹ else dirac θ`. `ObsArray` and `IsBOLD` are the platform's model of independent observations and of the BOLD selection rule.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, Theorems 3 and 4, pp. 3374-3375, Assumptions 1-4, p. 3373 ("can be shown to hold on a variety of useful output distributions"); BOLD for other families, p. 3372.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_learns_optimality_conditions_exponential
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then expMeasure θ⁻¹ else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (X : ℕ → Ω → Fin M)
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
