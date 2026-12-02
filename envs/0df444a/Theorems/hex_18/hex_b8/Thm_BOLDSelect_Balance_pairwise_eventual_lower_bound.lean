-- Prove2me | Theorems.hex_18.hex_b8.Thm_BOLDSelect_Balance_pairwise_eventual_lower_bound
-- name    : BOLDSelect.Balance.pairwise_eventual_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:12:14.438076+00:00
-- url     : https://prove2.me/theorems/18b84a43-a26a-5281-822a-f885a352168d
-- title:
--   Pairwise LDP lower bound: $P(\theta^n_x\le\theta^n_y)\ge e^{-m_1(I_1+|l_1|\delta+\varepsilon)-m_2(I_2+|l_2|\delta+\varepsilon)}$ eventually
-- statement:
--   **Asymptotic large-deviations lower bound for a pairwise comparison of sample means.**
--
--   Consider the sampling model of the paper: observations $W_{x,k}$ are mutually independent and $W_{x,k}$ has law $F_x$. Let $x\neq y$ be two systems with cumulant generating functions $\Psi_x$ and $\Psi_y$. Let $l_1$ and $l_2$ be interior points of the domains of their moment generating functions, with tilted means
--   $$v_1=\Psi_x'(l_1),\qquad v_2=\Psi_y'(l_2),\qquad v_1+2\delta\le v_2,\quad\delta>0,$$
--   and write $I_1=l_1v_1-\Psi_x(l_1)$ and $I_2=l_2v_2-\Psi_y(l_2)$ for the Legendre transforms $\Psi_x^*(v_1)$ and $\Psi_y^*(v_2)$. Suppose the sample counts $m_1(n),m_2(n)$ of the two systems tend to infinity. Then for every $\varepsilon>0$, for all sufficiently large $n$,
--   $$P\big(\theta^n_x\le\theta^n_y\big)\ \ge\ \exp\!\Big(-\big[m_1(n)\big(I_1+|l_1|\delta+\varepsilon\big)+m_2(n)\big(I_2+|l_2|\delta+\varepsilon\big)\big]\Big),$$
--   where $\theta^n_x$ and $\theta^n_y$ are the sample means of the first $m_1(n)$ and $m_2(n)$ observations.
--
--   When $m_i(n)/n\to\alpha_i$, this gives
--   $$\liminf_n\frac1n\log P(\theta^n_x\le\theta^n_y)\ge-\big(\alpha_1\Psi_x^*(v_1)+\alpha_2\Psi_y^*(v_2)\big)-O(\delta+\varepsilon)$$
--   for every pair of tilted means with $v_1<v_2$. Taking the infimum over such pairs gives the lower half of the identity between the pairwise rate (3) and formula (4) on p. 3370 of the paper. The upper half is `pairwise_ldp_upper_bound`.
--
--   **Formalization Note.** The sampling model is `ObsArray P F W`. $\Psi$ is `cgf id`, tilted means are `deriv (cgf id (F x)) l`, and "for all sufficiently large $n$" is `∀ᶠ n in atTop`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3370: the Gärtner–Ellis theorem applied to derive eq. (4) (lower-bound half: asymptotic pairwise large-deviations lower bound; Dembo and Zeitouni 2009, Section 2.2.1, proof of Cramér's theorem, lower bound)

import Theorems.hex_63.hex_bc.Thm_BOLDSelect_Balance_pairwise_sampleMean_lower_bound
import Theorems.hex_d4.hex_7d.Thm_BOLDSelect_Balance_cramer_sampleMean_eventual_lower

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

theorem pairwise_eventual_lower_bound {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (x y : Fin M) (hxy : x ≠ y) (l₁ l₂ : ℝ)
    (hl₁ : l₁ ∈ interior (integrableExpSet id (F x)))
    (hl₂ : l₂ ∈ interior (integrableExpSet id (F y))) (δ : ℝ) (hδ : 0 < δ)
    (hv : deriv (cgf id (F x)) l₁ + 2 * δ ≤ deriv (cgf id (F y)) l₂)
    (m₁ m₂ : ℕ → ℕ) (hm₁ : Tendsto m₁ atTop atTop) (hm₂ : Tendsto m₂ atTop atTop)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ENNReal.ofReal (Real.exp (-(m₁ n * (l₁ * deriv (cgf id (F x)) l₁ - cgf id (F x) l₁ +
          |l₁| * δ + ε) + m₂ n * (l₂ * deriv (cgf id (F y)) l₂ - cgf id (F y) l₂ +
          |l₂| * δ + ε)))) ≤
        P {ω | (∑ k ∈ Finset.range (m₁ n), W x k ω) / (m₁ n) ≤
          (∑ k ∈ Finset.range (m₂ n), W y k ω) / (m₂ n)} := by sorry

end BOLDSelect.Balance
