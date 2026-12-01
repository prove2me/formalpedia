-- Prove2me | Theorems.hex_06.hex_94.Thm_BOLDSelect_Balance_bold_learns_optimality_conditions_gaussian
-- name    : BOLDSelect.Balance.bold_learns_optimality_conditions_gaussian
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T02:11:23.873823+00:00
-- url     : https://prove2.me/theorems/0694cb31-a676-5928-a881-6db74f89d813
-- title:
--   BOLD learns the optimality conditions for normal sampling distributions
-- statement:
--   This is the conclusion of Theorems 3 and 4 of the source for normal sampling distributions, with no further assumptions.
--
--   Let $M>2$ alternatives have normal sampling distributions: alternative $x$ is sampled from $\mathcal N(\mu_x,\lambda_x^2)$ with $\lambda_x^2>0$, the means $\mu_x$ are distinct, and $x^*$ is the alternative with the largest mean. The observations $W^k_x$ ($x$ an alternative, $k\ge0$) are mutually independent with these laws. Let $(x^n)$ be any run of BOLD (Figure 1) that uses the normal plug-in rate functions $I_x(u;\theta)=(u-\theta)^2/(2\lambda_x^2)$, starting from arbitrary initial means $\theta^0$. Write $N^n_x$ for the sample sizes and $\theta^n_x$ for the sample means. Then, almost surely,
--
--   1. (total balance, Theorem 3)
--   $$
--   \sum_{x\neq x^*}\frac{I_{x^*}(u^n_{x^*,x};\theta^n_{x^*})}{I_x(u^n_{x^*,x};\theta^n_x)}\longrightarrow1;
--   $$
--   2. (individual balance, Theorem 4) for all $y,z\neq x^*$,
--   $$
--   \frac{\Gamma^n_{x^*,y}}{\Gamma^n_{x^*,z}}\longrightarrow1 .
--   $$
--
--   In the normal case BOLD therefore learns the optimality conditions (5)–(6), equivalently the normal conditions (7)–(8), of the optimal static allocation. The source notes (p. 3375) that the normal case was treated earlier for a BOLD-like algorithm (Chen and Ryzhov 2019b), and that there the analysis simplifies.
--
--   **Formalization Note** The family is `Fam x θ = gaussianReal θ (s x)` with nonzero variances `s x`. The ratios are computed in $[0,\infty]$ exactly as in the general statements of Theorems 3 and 4.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, Theorems 3 and 4, p. 3374, specialized to the normal example of §2 (p. 3371) and §3 ((14)-(15), p. 3372); remark on the normal case, p. 3375.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_learns_optimality_conditions_gaussian
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0)
    (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (X : ℕ → Ω → Fin M)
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
