-- Prove2me | Theorems.hex_21.hex_7e.Thm_BOLDSelect_Balance_pics_rate_eq_pairwise_inf
-- name    : BOLDSelect.Balance.pics_rate_eq_pairwise_inf
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T15:11:37.933482+00:00
-- url     : https://prove2.me/theorems/217e1a9d-5c7d-5111-80ad-000b9d63cc7c
-- title:
--   PICS rate (1) equals $\Gamma(\beta;\mu)=\min_x\Gamma_x$ with the pairwise infimum (4)
-- statement:
--   **Equation (1) in the paper's form: the PICS rate of a static allocation equals $\Gamma(\beta;\mu)=\min_x\Gamma_x(\beta)$, with $\Gamma_x$ the pairwise infimum (4).**
--
--   Let $\theta\mapsto F_x(\theta)$ be families of probability laws on $\mathbb R$. The true law $F_x(\mu_x)$ of system $x$ has mean $\mu_x$, is not a point mass, and has a cumulant generating function $\Lambda_x$ that is finite near $0$. Let $I_x(v)=\sup_l(lv-\Lambda_x(l))$. Let the observations $W_{x,k}\sim F_x(\mu_x)$ be mutually independent, and let the sample counts satisfy $N^n_x/n\to\beta_x>0$.
--
--   Assume that $\beta$ admits balanced tilts relative to the best system $x^*$. That is, for each $x\ne x^*$ there are interior points $l^*_x$ and $l_x\ge0$ of the domains of $\Lambda_{x^*}$ and $\Lambda_x$ with a common tilted mean $u_x=\Lambda_{x^*}'(l^*_x)=\Lambda_x'(l_x)$ and with the balance condition (9), $\beta_{x^*}l^*_x+\beta_xl_x=0$. Then the probability of incorrect selection $\mathrm{IS}_n=\{\exists x\ne x^*:\theta^n_{x^*}\le\theta^n_x\}$ satisfies
--   $$-\frac1n\log P(\mathrm{IS}_n)\ \longrightarrow\ \Gamma(\beta;\mu)=\min_{x\ne x^*}\ \inf_{v\in[\mu_x,\mu_{x^*}]}\Big[\beta_{x^*}I_{x^*}(v)+\beta_xI_x(v)\Big].$$
--
--   This is equation (1) on p. 3369 with the rate written exactly as the objective of the allocation problem (2), using the pairwise form (4) on p. 3370. It is the statement that justifies the optimization (2): maximizing $\Gamma(\cdot;\mu)$ over allocations maximizes the exponential decay rate of the probability of incorrect selection.
--
--   **Formalization Note.** The pairwise rate is written with `rateE Fam x v θ`, the Cramér rate function of `Fam x θ` valued in $[0,\infty]$, and converted to a real number with `toReal`. It is finite here because the infimum is attained at $u_x$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3369: equation (1) with the rate Gamma(alpha; mu) = min_x Gamma_x(alpha) of problem (2); p. 3370: pairwise rate (4) and its Gartner-Ellis form (3) with condition (9)

import Theorems.hex_99.hex_62.Thm_BOLDSelect_Balance_pics_rate_general
import Theorems.hex_98.hex_23.Thm_BOLDSelect_Balance_pairwise_rate_inf_eq_legendre

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

theorem pics_rate_eq_pairwise_inf {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Fam : Fin M → ℝ → Measure ℝ) (μ : Fin M → ℝ)
    (hprob : ∀ x, IsProbabilityMeasure (Fam x (μ x)))
    (hmean : ∀ x, ∫ t, t ∂(Fam x (μ x)) = μ x)
    (h0 : ∀ x, (0 : ℝ) ∈ interior (integrableExpSet id (Fam x (μ x))))
    (hnd : ∀ x, ∀ c : ℝ, Fam x (μ x) {c}ᶜ ≠ 0)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (xstar : Fin M) (hne : ∃ x, x ≠ xstar)
    (N : Fin M → ℕ → ℕ) (β : Fin M → ℝ) (hβ : ∀ x, 0 < β x)
    (hN : ∀ x, Tendsto (fun n : ℕ => (N x n : ℝ) / n) atTop (𝓝 (β x)))
    (lstar l u : Fin M → ℝ)
    (hlstar : ∀ x, x ≠ xstar → lstar x ∈ interior (integrableExpSet id (Fam xstar (μ xstar))))
    (hl : ∀ x, x ≠ xstar → l x ∈ interior (integrableExpSet id (Fam x (μ x))))
    (hustar : ∀ x, x ≠ xstar → deriv (cgf id (Fam xstar (μ xstar))) (lstar x) = u x)
    (hu : ∀ x, x ≠ xstar → deriv (cgf id (Fam x (μ x))) (l x) = u x)
    (hbal : ∀ x, x ≠ xstar → β xstar * lstar x + β x * l x = 0)
    (hl0 : ∀ x, x ≠ xstar → 0 ≤ l x) :
    Tendsto (fun n : ℕ => -Real.log (P.real {ω | ∃ x, x ≠ xstar ∧
        (∑ j ∈ Finset.range (N xstar n), W xstar j ω) / N xstar n ≤
          (∑ j ∈ Finset.range (N x n), W x j ω) / N x n}) / n) atTop
      (𝓝 (⨅ x : {x : Fin M // x ≠ xstar},
        (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (β x) * rateE Fam x v (μ x)).toReal)) := by sorry

end BOLDSelect.Balance
