-- Prove2me | Theorems.hex_14.hex_b3.Thm_SelectiveDisclosure_margin_lemma
-- name    : SelectiveDisclosure.margin_lemma
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:49:14.611198+00:00
-- url     : https://prove2.me/theorems/14b3543e-52a3-56ce-998b-9f8f0fcb10b8
-- title:
--   Margin lemma: partial unraveling of a non-credible optimal posterior loses uniformly
-- statement:
--   Let $\sigma^*$ be the unique optimal experiment (Assumption 2), let $\pi^*$ be a posterior it induces, and write $\bar u(\pi^*)$ for the sender's payoff at $\pi^*$ under sender-preferred tie-breaking and $u(\theta)=\bar u(\delta_\theta)$. Suppose $\pi^*$ is **not credible** at a state $\theta_1$: $\pi^*(\theta_1)>0$ and $u(\theta_1)>\bar u(\pi^*)$.
--
--   For a belief $\mu\in\Delta(\Theta)$ and a vector $m$ with $0\le m\le\mu$ coordinatewise, consider the **one-pool split** of $\mu$. It pools the mass $m$ into one posterior, $m/\sum_\theta m(\theta)$, and reveals the remaining mass $\mu-m$ state by state. Its value is
--
--   $$
--   P(\mu,m)\;=\;\Big(\sum_\theta m(\theta)\Big)\,\bar u(m)\;+\;\sum_\theta\big(\mu(\theta)-m(\theta)\big)\,u(\theta),
--   $$
--
--   where $\bar u(m)$ is evaluated at the normalized pool (the receiver's best replies are invariant under positive scaling).
--
--   **Claim.** There are $\eta>0$ and $r>0$ such that for every $\mu\in\Delta(\Theta)$ with $\|\mu-\pi^*\|_\infty\le r$ and every $0\le m\le\mu$:
--
--   1. $P(\mu,m)\le u(\theta_1)-\eta$;
--   2. if the split reveals at least a quarter of the prior weight of $\theta_1$, $\mu(\theta_1)-m(\theta_1)\ge\pi^*(\theta_1)/4$, then $P(\mu,m)\le\bar u(\pi^*)-\eta$.
--
--   The lemma quantifies how uniqueness of $\sigma^*$ separates a non-credible posterior from every partial unraveling of it. A sender who reveals the non-credible state $\theta_1$ and pools the rest loses a uniform amount relative to $\bar u(\pi^*)$, robustly in the posterior. This margin is what keeps the dominant type from imitating cherry-picking types in the approximate-commitment equilibria of Theorem 3.
-- source:
--   Auxiliary to arXiv:2601.05914v1, Theorem 3 (p. 13) and Appendix G (uniqueness of the optimal experiment, Assumption 2, p. 8)

import Mathlib
import Definitions.hex_08.hex_b1.Def_SelectiveDisclosure_Belief

open MeasureTheory

namespace SelectiveDisclosure

/-- **Margin lemma.** Near a non-credible posterior `π*` of the unique optimal experiment, every
one-pool split (pool `m ≤ μ`, the rest revealed state by state) is worth less than `u(θ₁) − η`,
and one revealing at least `π*(θ₁)/4` of the non-credible state `θ₁` is worth less than
`ū(π*) − η`. -/
theorem margin_lemma {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
    (E : Environment Θ A) (σstar : ProbabilityMeasure (Belief Θ))
    (hA2 : E.IsUniqueOptimal σstar) (πs : Belief Θ) (hπ : Induces σstar πs) (θ1 : Θ)
    (hθ1 : 0 < (πs : Θ → ℝ) θ1) (hnc : E.uBar πs < E.uState θ1) :
    ∃ η > 0, ∃ r > 0, ∀ μ ∈ stdSimplex ℝ Θ, ‖μ - (πs : Θ → ℝ)‖ ≤ r →
      ∀ m : Θ → ℝ, (∀ θ, 0 ≤ m θ) → (∀ θ, m θ ≤ μ θ) →
        (∑ θ, m θ) * E.uBar m + ∑ θ, (μ θ - m θ) * E.uState θ ≤ E.uState θ1 - η ∧
        ((πs : Θ → ℝ) θ1 / 4 ≤ μ θ1 - m θ1 →
          (∑ θ, m θ) * E.uBar m + ∑ θ, (μ θ - m θ) * E.uState θ ≤ E.uBar πs - η) := by
  sorry

end SelectiveDisclosure
