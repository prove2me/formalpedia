-- Prove2me | Theorems.hex_48.hex_3a.Thm_BOLDSelect_Balance_bold_poisson_inconsistent_with_positive_probability
-- name    : BOLDSelect.Balance.bold_poisson_inconsistent_with_positive_probability
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T19:34:23.128822+00:00
-- url     : https://prove2.me/theorems/483a89ca-8993-5d90-b4d2-f6674c92f517
-- title:
--   Poisson BOLD is inconsistent with positive probability (Theorem 1 fails for Poisson outputs)
-- statement:
--   For Poisson outputs, BOLD fails to be consistent with positive probability. This is a counterexample to the conclusion of Theorem 1 for this discrete family.
--
--   Let there be $M>2$ alternatives with Poisson outputs of means $\mu_x>0$, and let $\{W^k_x\}$ be independent observations with $W^k_x\sim\mathrm{Poisson}(\mu_x)$. Let $x^0,x^1,\dots$ be any run of BOLD (Figure 1) on these observations, started from an initial vector $\theta^0$ with all $\theta^0_x>0$. Then for every alternative $z$,
--
--   $$
--   \mathbb P\big(N^n_z\le 1\ \text{for all } n\big)>0,\qquad\text{in particular}\qquad \mathbb P\big(N^n_z\not\to\infty\big)>0 .
--   $$
--
--   The bad event is that the first observation of $z$ is $0$ and the first observation of every other alternative is positive. It has probability $e^{-\mu_z}\prod_{y\neq z}(1-e^{-\mu_y})>0$. On this event every $y\neq z$ keeps a positive sample mean forever. Once $z$ is sampled, its sample mean is $0$, and from then on BOLD never chooses it again. Either the $z$-term of (12) is infinite, so BOLD samples the current best, or $\Gamma_{b,z}=\infty$, so $z$ loses the argmin (13). In the paper, Theorem 1 states $N^n_x\to\infty$ for all $x$ under Assumptions 1–3, and the discussion of Step 1 presents BOLD as accommodating discrete sampling distributions (p. 3372). Poisson outputs are not covered by the parameter-space convention, and this result shows that Theorem 1 genuinely fails for them.
--
--   **Formalization Note** The observations are an `ObsArray` with laws `Fam x (μ x)`, and `X · ω` is a BOLD run for every $\omega$, with arbitrary tie-breaking. The family is $\theta\mapsto\mathrm{Poisson}(\theta)$ pushed forward to $\mathbb R$, with a Dirac mass at $\theta\le0$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Theorem 1 (consistency), p. 3374; Figure 1 (BOLD algorithm, eqs. (10)-(13)) and the remark on Step 1 and discrete distributions, p. 3372; Poisson family

import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_poisson_inconsistent_with_positive_probability
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμpos : ∀ x, 0 < μ x)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) (z : Fin M) :
    0 < P {ω | ∀ n, sampleCount (fun m => X m ω) n z ≤ 1} ∧
      0 < P {ω | ¬ Tendsto (fun n => sampleCount (fun m => X m ω) n z) atTop atTop} := by sorry

end BOLDSelect.Balance
