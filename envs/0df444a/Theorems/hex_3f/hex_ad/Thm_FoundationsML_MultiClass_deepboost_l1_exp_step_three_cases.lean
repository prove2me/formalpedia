-- Prove2me | Theorems.hex_3f.hex_ad.Thm_FoundationsML_MultiClass_deepboost_l1_exp_step_three_cases
-- name    : FoundationsML.MultiClass.deepboost_l1_exp_step_three_cases
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:53:45.838568+00:00
-- url     : https://prove2.me/theorems/3fadba2e-98a0-5343-8c26-9e593b7350ab
-- title:
--   DeepBoost step size with $\ell_1$ capacity penalty: the three-case closed form (Figure 2, lines 12–16) is the exact line-search minimizer
-- statement:
--   This theorem verifies the closed-form step size of the DeepBoost algorithm of Cortes, Mohri and Syed (*Deep Boosting*, ICML 2014, Section 3, Figure 2, lines 12–16) for the exponential loss. DeepBoost is the binary ancestor of the multi-class DeepBoost algorithms of Kuznetsov, Mohri and Syed (NIPS 2014). The step exactly minimizes the $\ell_1$-penalized objective along the chosen coordinate.
--
--   **Setting.** Let $(x_1,y_1),\dots,(x_m,y_m)$, $m\ge1$, be a sample with real labels $y_i$. Let $h_1,\dots,h_N:\mathcal X\to\mathbb R$ be base hypotheses, and let $\Lambda_1,\dots,\Lambda_N$ be the capacity-dependent penalties $\Lambda_j=\lambda r_j+\beta$, with $\Lambda_k\ge0$. The DeepBoost objective (4) is
--   $$
--   F(\alpha)=\frac1m\sum_{i=1}^me^{1-y_if_\alpha(x_i)}+\sum_{j=1}^N\Lambda_j|\alpha_j|,\qquad f_\alpha=\sum_j\alpha_jh_j .
--   $$
--   At the current point $\alpha$ and the selected coordinate $k$, let $S=\sum_ie^{1-y_if_\alpha(x_i)}$, $D(i)=e^{1-y_if_\alpha(x_i)}/S$ (Eq. (5)), and $\epsilon=\frac12\big(1-\mathbb E_{i\sim D}[y_ih_k(x_i)]\big)$ (Eq. (6)). Assume $y_ih_k(x_i)\in\{-1,+1\}$ for every $i$, and $0<\epsilon<1$.
--
--   **Statement.** Put $B=\Lambda_km/(2\epsilon S)$, $E=(1-\epsilon)e^{\alpha_k}-\epsilon e^{-\alpha_k}$, and
--   $$
--   \eta_t=\begin{cases}-\alpha_k,&|E|\le\Lambda_km/S,\\[1mm]
--   \log\Big[-B+\sqrt{B^2+\frac{1-\epsilon}{\epsilon}}\Big],&E>\Lambda_km/S,\\[1mm]
--   \log\Big[B+\sqrt{B^2+\frac{1-\epsilon}{\epsilon}}\Big],&\text{otherwise.}\end{cases}
--   $$
--   Then $F(\alpha+\eta_te_k)\le F(\alpha+\eta'e_k)$ for every $\eta'\in\mathbb R$.
--
--   In words, lines 12–16 of Figure 2 compute $\eta_t=\operatorname{argmin}_\eta F(\alpha+\eta e_k)$. The first case is the soft-threshold that sets $\alpha_k$ to zero; the other two are the stationary points on either side of the kink of $|\alpha_k+\eta|$.
--
--   **Formalization Note.** Labels are real numbers and only the products $y_ih_k(x_i)\in\{\pm1\}$ are constrained; this is the case of $\pm1$-valued classifiers in which the line search is exact.
-- source:
--   Cortes, Mohri, Syed, Deep Boosting, ICML 2014 (https://proceedings.mlr.press/v32/cortesb14.pdf), Section 3.1, objective (4) F(alpha) with Lambda_j|alpha_j|, distribution (5), weighted error (6), and Figure 2 (DeepBoost pseudocode), lines 12-16, exponential loss; this is the binary algorithm that Kuznetsov-Mohri-Syed (Multi-Class Deep Boosting, NIPS 2014) extend to the multi-class setting

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem deepboost_l1_exp_step_three_cases {X : Type*} {m N : ℕ} (hm : 0 < m)
    (x : Fin m → X) (y : Fin m → ℝ) (h : Fin N → X → ℝ) (Λ : Fin N → ℝ)
    (α : Fin N → ℝ) (k : Fin N) (hΛ : 0 ≤ Λ k)
    (hpm : ∀ i, y i * h k (x i) = 1 ∨ y i * h k (x i) = -1) :
    let f : (Fin N → ℝ) → Fin m → ℝ := fun α i => ∑ j, α j * h j (x i)
    let F : (Fin N → ℝ) → ℝ := fun α => (1 / m) * (∑ i, Real.exp (1 - y i * f α i)) +
      ∑ j, Λ j * |α j|
    let S : ℝ := ∑ i, Real.exp (1 - y i * f α i)
    let D : Fin m → ℝ := fun i => Real.exp (1 - y i * f α i) / S
    let ε : ℝ := (1 / 2) * (1 - ∑ i, D i * (y i * h k (x i)))
    0 < ε → ε < 1 →
    let B : ℝ := Λ k * m / (2 * ε * S)
    let ηt : ℝ :=
      if |(1 - ε) * Real.exp (α k) - ε * Real.exp (-α k)| ≤ Λ k * m / S then -α k
      else if (1 - ε) * Real.exp (α k) - ε * Real.exp (-α k) > Λ k * m / S then
        Real.log (-B + Real.sqrt (B ^ 2 + (1 - ε) / ε))
      else Real.log (B + Real.sqrt (B ^ 2 + (1 - ε) / ε))
    (∀ η' : ℝ, F (α + ηt • Pi.single k 1) ≤ F (α + η' • Pi.single k 1)) := by sorry

end FoundationsML.MultiClass
