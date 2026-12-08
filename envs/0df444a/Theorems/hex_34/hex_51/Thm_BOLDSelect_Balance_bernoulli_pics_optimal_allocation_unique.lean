-- Prove2me | Theorems.hex_34.hex_51.Thm_BOLDSelect_Balance_bernoulli_pics_optimal_allocation_unique
-- name    : BOLDSelect.Balance.bernoulli_pics_optimal_allocation_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T15:46:07.203914+00:00
-- url     : https://prove2.me/theorems/34517245-e07f-52b9-a168-56556aaba9b7
-- title:
--   Bernoulli: the allocation maximizing the PICS decay rate is unique
-- statement:
--   **For Bernoulli outputs, the static allocation that maximizes the PICS decay rate is unique.**
--
--   Consider $M$ Bernoulli systems with success probabilities $p_x\in(0,1)$, and a unique best system $x^*$ ($p_x<p_{x^*}$ for $x\ne x^*$, with at least one $x\ne x^*$). For an allocation $\gamma$ with positive entries, let $U_x(\gamma)\in(0,1)$ be the point whose logit is the $\gamma$-weighted average of $\operatorname{logit}p_{x^*}$ and $\operatorname{logit}p_x$, where $\operatorname{logit}t=\log\frac t{1-t}$. Let $K(u\|p)=u\log\frac up+(1-u)\log\frac{1-u}{1-p}$, and set
--   $$E(\gamma)=\min_{x\ne x^*}\Big[\gamma_{x^*}K(U_x(\gamma)\|p_{x^*})+\gamma_xK(U_x(\gamma)\|p_x)\Big].$$
--   $E(\gamma)$ is the large-deviations rate (1) of the probability of incorrect selection under static sampling with proportions $\gamma$, and the objective $\Gamma(\gamma;\mu)$ of problem (2).
--
--   Let $\alpha$ and $\beta$ be probability vectors with positive entries, each of which maximizes $E$ among all probability vectors with positive entries:
--   $$E(\delta)\le E(\alpha)\quad\text{and}\quad E(\delta)\le E(\beta)\qquad\text{for every such }\delta.$$
--   Then $\alpha=\beta$.
--
--   Together with the existence of a maximizer and the identification of $E$ as the PICS rate, this shows that the optimal static allocation $\alpha^*$ of the paper (p. 3369) is well defined for Bernoulli outputs. This is the allocation that BOLD is proved to learn.
--
--   **Formalization Note.** The map $U$ is passed with its logistic formula $U=(1+e^{-L})^{-1}$. $E$ is introduced by a `let` and written as an infimum over `{x // x ≠ xstar}`. No probability space is involved: this is a statement about the deterministic optimization problem (2) in closed form.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3369: the optimal static allocation alpha* as the solution of (2), Gamma(alpha; mu) = min_x Gamma_x with (4); uniqueness for Bernoulli outputs (p. 3372)

import Theorems.hex_3b.hex_c2.Thm_BOLDSelect_Balance_bernoulli_optimal_allocation_unique
import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

theorem bernoulli_pics_optimal_allocation_unique {M : ℕ} (p : Fin M → ℝ)
    (hp : ∀ x, 0 < p x ∧ p x < 1) (xstar : Fin M) (hne : ∃ x, x ≠ xstar)
    (hxstar : ∀ x, x ≠ xstar → p x < p xstar)
    (U : (Fin M → ℝ) → Fin M → ℝ)
    (hU : ∀ γ x, U γ x = (1 + Real.exp (-((γ xstar * Real.log (p xstar / (1 - p xstar)) +
      γ x * Real.log (p x / (1 - p x))) / (γ xstar + γ x))))⁻¹) :
    let E : (Fin M → ℝ) → ℝ := fun γ => ⨅ x : {x : Fin M // x ≠ xstar},
      (γ xstar * (U γ x * Real.log (U γ x / p xstar) +
          (1 - U γ x) * Real.log ((1 - U γ x) / (1 - p xstar))) +
        γ x * (U γ x * Real.log (U γ x / p x) + (1 - U γ x) * Real.log ((1 - U γ x) / (1 - p x))))
    ∀ α β : Fin M → ℝ, (∀ x, 0 < α x) → ∑ x, α x = 1 → (∀ x, 0 < β x) → ∑ x, β x = 1 →
      (∀ δ : Fin M → ℝ, (∀ x, 0 < δ x) → ∑ x, δ x = 1 → E δ ≤ E α) →
      (∀ δ : Fin M → ℝ, (∀ x, 0 < δ x) → ∑ x, δ x = 1 → E δ ≤ E β) → α = β := by sorry

end BOLDSelect.Balance
