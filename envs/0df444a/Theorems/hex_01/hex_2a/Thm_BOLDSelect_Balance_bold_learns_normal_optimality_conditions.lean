-- Prove2me | Theorems.hex_01.hex_2a.Thm_BOLDSelect_Balance_bold_learns_normal_optimality_conditions
-- name    : BOLDSelect.Balance.bold_learns_normal_optimality_conditions
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T02:35:23.54449+00:00
-- url     : https://prove2.me/theorems/012a3a0d-d53a-5ddc-8c24-66fb00d2bcc4
-- title:
--   BOLD asymptotically satisfies the normal optimality conditions (7)–(8)
-- statement:
--   This is the explicit normal-distribution form of Theorems 3 and 4: BOLD asymptotically satisfies the normal optimality conditions (7)–(8).
--
--   Let $M>2$ alternatives have normal sampling distributions $\mathcal N(\mu_x,\lambda_x^2)$ with $\lambda_x^2>0$ and distinct means, and let $x^*$ be the alternative with the largest mean. The observations $W^k_x$ are mutually independent with these laws. Let $(x^n)$ be any run of BOLD (Figure 1) for these normal families, started from arbitrary initial means. Write $N^n_x$ for the sample sizes and $\theta^n_x$ for the sample means. Then, almost surely,
--
--   1. (total balance, normal form (7))
--   $$
--   \frac{\sum_{x\neq x^*}\bigl(N^n_x/\lambda_x\bigr)^2}{\bigl(N^n_{x^*}/\lambda_{x^*}\bigr)^2}\longrightarrow1;
--   $$
--   2. (individual balance, normal form (8)) for all $y,z\neq x^*$,
--   $$
--   \frac{(\theta^n_y-\theta^n_{x^*})^2\big/\bigl(\lambda_{x^*}^2/N^n_{x^*}+\lambda_y^2/N^n_y\bigr)}{(\theta^n_z-\theta^n_{x^*})^2\big/\bigl(\lambda_{x^*}^2/N^n_{x^*}+\lambda_z^2/N^n_z\bigr)}\longrightarrow1 .
--   $$
--
--   The source derives (7)–(8) as the normal forms of the optimality conditions (5)–(6) of the optimal static allocation (p. 3371), and (14)–(15) as the normal forms of the BOLD rule (p. 3372). This theorem states that the sample sizes produced by BOLD satisfy (7) and (8), with plug-in means, in the limit.
--
--   **Formalization Note** The family is `Fam x θ = gaussianReal θ (s x)` with nonzero variances `s x` $=\lambda_x^2$; all quantities are real numbers (divisions by zero, which can only occur at finitely many stages, are Lean's junk value $0$).
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, Theorems 3 and 4, p. 3374, in the normal forms (7)-(8) of §2, p. 3371, and (14)-(15) of §3, p. 3372.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_learns_normal_optimality_conditions
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0)
    (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n =>
        (∑ x ∈ Finset.univ.erase xstar, ((sampleCount (fun m => X m ω) n x : ℝ) ^ 2 / s x)) /
          ((sampleCount (fun m => X m ω) n xstar : ℝ) ^ 2 / s xstar)) atTop (𝓝 1) ∧
      ∀ y z : Fin M, y ≠ xstar → z ≠ xstar →
        Tendsto (fun n =>
          ((sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n y -
              sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n xstar) ^ 2 /
            ((s xstar : ℝ) / sampleCount (fun m => X m ω) n xstar +
              (s y : ℝ) / sampleCount (fun m => X m ω) n y)) /
          ((sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n z -
              sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n xstar) ^ 2 /
            ((s xstar : ℝ) / sampleCount (fun m => X m ω) n xstar +
              (s z : ℝ) / sampleCount (fun m => X m ω) n z))) atTop (𝓝 1) := by sorry

end BOLDSelect.Balance
