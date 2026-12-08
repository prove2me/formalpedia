-- Prove2me | Theorems.hex_43.hex_a0.Thm_BOLDSelect_Balance_bold_pics_tendsto_zero_of_atomless
-- name    : BOLDSelect.Balance.bold_pics_tendsto_zero_of_atomless
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T20:56:01.765208+00:00
-- url     : https://prove2.me/theorems/43a0a4da-2eb7-5e13-9517-ca2c7697b668
-- title:
--   BOLD under Assumptions 1–3, atomless outputs: the probability of incorrect selection tends to $0$
-- statement:
--   Under Assumptions 1–3, for sampling distributions without atoms and generic initial means, the probability that BOLD selects a wrong alternative tends to zero.
--
--   Let the sampling family $\{F_x(\theta)\}$ satisfy the parameter-space convention with compact sets $H_x=[a_x,b_x]$ containing the true means $\mu_x$ in their interiors, together with Assumptions 1–3 (pp. 3373–3374). Let the means be distinct with unique best alternative $x^*$, and let every sampling distribution $F_x(\mu_x)$ be atomless. Let $\{W^k_x\}$ be independent observations with $W^k_x\sim F_x(\mu_x)$. Let $x^0,x^1,\dots$ be any measurable run of BOLD (Figure 1) started from admissible initial means $\theta^0_x\in\Theta_x$ satisfying the genericity condition $\theta^0_y\ne\mu_x$ for $x\ne y$. Then
--
--   $$
--   \lim_{n\to\infty}\mathbb P\big(x^*\notin\arg\max_x\theta^n_x\big)=0 .
--   $$
--
--   The paper's consistency theorem (Theorem 1, p. 3374) is established here for atomless families, and consistency forces the probability of incorrect selection $\mathbb P(x^{*,n}\ne x^*)$ (p. 3369) to vanish. Atoms matter: for the Poisson family the same probability stays bounded away from zero.
--
--   **Formalization Note** The allocation decisions `X n` are assumed measurable. The atomless hypothesis is `Fam x (μ x) {c} = 0` for every point $c$. The genericity condition on $\theta^0$ rules out an initial mean that coincides exactly with another alternative's true mean.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2: probability of incorrect selection P(x^{*,n} != x^*), p. 3369; BOLD Figure 1, p. 3372; Section 4: Theorem 1 (consistency), p. 3374; Assumptions 1-3, pp. 3373-3374

import Mathlib
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_pics_tendsto_zero_of_atomless
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (a b : Fin M → ℝ) (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (Θ : Fin M → Set ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (hA3 : Assumption3 Fam)
    (hatom : ∀ x c, Fam x (μ x) {c} = 0)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, θ0 x ∈ Θ x) (hθ0' : ∀ x y, x ≠ y → θ0 y ≠ μ x)
    (X : ℕ → Ω → Fin M) (hXm : ∀ n, Measurable (X n))
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    Tendsto (fun n => P {ω | xstar ∉
      argmaxSet (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n)}) atTop (𝓝 0) := by sorry

end BOLDSelect.Balance
