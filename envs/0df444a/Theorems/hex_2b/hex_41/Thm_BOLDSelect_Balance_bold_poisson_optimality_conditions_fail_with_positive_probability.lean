-- Prove2me | Theorems.hex_2b.hex_41.Thm_BOLDSelect_Balance_bold_poisson_optimality_conditions_fail_with_positive_probability
-- name    : BOLDSelect.Balance.bold_poisson_optimality_conditions_fail_with_positive_probability
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T19:47:28.423149+00:00
-- url     : https://prove2.me/theorems/2b418d7f-c7a2-5fc8-8c52-45b807f13047
-- title:
--   Poisson BOLD fails the optimality conditions (5)–(6) with positive probability
-- statement:
--   For Poisson outputs, the optimality conditions that BOLD is claimed to learn fail with positive probability. This is a counterexample to the paper's concluding claim for this discrete family.
--
--   Let there be $M>2$ alternatives with Poisson outputs of distinct positive means $\mu_x>0$ and a unique best alternative $x^*$. Let $\{W^k_x\}$ be independent observations with $W^k_x\sim\mathrm{Poisson}(\mu_x)$. Let $x^0,x^1,\dots$ be any run of BOLD (Figure 1) on these observations, started from an initial vector $\theta^0$ with all $\theta^0_x>0$. Write $N^n_x$ for the sample counts and $\theta^n_x$ for the sample means. Let
--
--   $$
--   \Delta^n=\sum_{x\neq x^*}\frac{I_{x^*}(r^n_x;\theta^n_{x^*})}{I_x(r^n_x;\theta^n_x)}
--   $$
--
--   be the balance sum (12), and $\Gamma^n_{x^*,x}$ the empirical rates (11), both evaluated at $(N^n,\theta^n)$. Then
--
--   $$
--   \mathbb P\Big(\neg\Big[\Delta^n\to1\ \text{ and }\ \frac{\Gamma^n_{x^*,y}}{\Gamma^n_{x^*,z}}\to1\ \text{ for all } y,z\neq x^*\Big]\Big)>0 .
--   $$
--
--   Hence the conclusion of Theorem 4 and the main result (BOLD asymptotically learns the solution of (5)–(6)) cannot hold almost surely for Poisson outputs.
--
--   The bad event is the one that freezes an alternative $z\neq x^*$: the first observation of $z$ is $0$, and the first observation of every other alternative is positive. On it, $N^n_z\le1$ forever. At every stage, either $z$ was never sampled, in which case the root of (10) for $(x^*,z)$ equals $\theta^n_{x^*}$ and $\Gamma^n_{x^*,z}=0$, or $\theta^n_z=0$, in which case $\Gamma^n_{x^*,z}=\infty$ or the $z$-term of $\Delta^n$ is infinite. Since $0/0=\infty/\infty=0$ in extended arithmetic, the ratio $\Gamma^n_{x^*,z}/\Gamma^n_{x^*,z}$ never approaches $1$ unless $\Delta^n=\infty$.
--
--   **Formalization Note** The observations are an `ObsArray` with laws `Fam x (μ x)`, and `X · ω` is a BOLD run for every $\omega$, with arbitrary tie-breaking. The family is $\theta\mapsto\mathrm{Poisson}(\theta)$ pushed forward to $\mathbb R$, with a Dirac mass at $\theta\le0$. Rates are `ℝ≥0∞`-valued, so $0/0=\infty/\infty=0$; the degenerate ratio is exactly what the formal conclusion compares to $1$. The hypotheses that the means are distinct and that $x^*$ is the unique best are part of the paper's setting; the proof does not use them.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 4: Theorem 4 and the concluding claim that BOLD asymptotically learns the solution of the optimality conditions (5)-(6), pp. 3374-3375; balance sum (12) and rates (11), p. 3372; Poisson family

import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_poisson_optimality_conditions_fail_with_positive_probability
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    0 < P {ω | ¬ (Tendsto (fun n => balanceSum Fam
        (sampleCount (fun m => X m ω) n)
        (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) xstar) atTop (𝓝 1) ∧
      ∀ y z : Fin M, y ≠ xstar → z ≠ xstar →
        Tendsto (fun n =>
        gammaRate Fam (sampleCount (fun m => X m ω) n)
          (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) xstar y /
        gammaRate Fam (sampleCount (fun m => X m ω) n)
          (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) xstar z) atTop (𝓝 1))} := by sorry

end BOLDSelect.Balance
