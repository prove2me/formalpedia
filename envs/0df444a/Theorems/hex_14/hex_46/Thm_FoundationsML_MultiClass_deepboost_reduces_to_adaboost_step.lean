-- Prove2me | Theorems.hex_14.hex_46.Thm_FoundationsML_MultiClass_deepboost_reduces_to_adaboost_step
-- name    : FoundationsML.MultiClass.deepboost_reduces_to_adaboost_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:36:10.90057+00:00
-- url     : https://prove2.me/theorems/14463fa9-d4ea-5864-b234-6db85ff8ab82
-- title:
--   With $\Lambda_k=0$ the DeepBoost step is AdaBoost's $\tfrac12\log\tfrac{1-\epsilon}{\epsilon}$ (Cortes–Mohri–Syed, Sec. 3.2)
-- statement:
--   This theorem formalizes the remark of Cortes, Mohri and Syed (*Deep Boosting*, ICML 2014, Section 3.2) that without capacity penalty, DeepBoost with the exponential loss takes exactly the AdaBoost step $\log\sqrt{(1-\epsilon_t)/\epsilon_t}$.
--
--   **Setting.** Let $(x_1,y_1),\dots,(x_m,y_m)$, $m\ge1$, be a sample with real labels, let $h_1,\dots,h_N:\mathcal X\to\mathbb R$, and let $\Lambda_1,\dots,\Lambda_N$ be penalties. The DeepBoost objective with the exponential loss is
--   $$
--   F(\alpha)=\frac1m\sum_{i=1}^me^{1-y_if_\alpha(x_i)}+\sum_{j=1}^N\Lambda_j|\alpha_j|,\qquad f_\alpha=\sum_j\alpha_jh_j .
--   $$
--   At the current point $\alpha$ and a coordinate $k$, let $S=\sum_ie^{1-y_if_\alpha(x_i)}$, $D(i)=e^{1-y_if_\alpha(x_i)}/S$, and let $\epsilon=\frac12\big(1-\mathbb E_{i\sim D}[y_ih_k(x_i)]\big)$ be the weighted error of $h_k$. Assume $y_ih_k(x_i)\in\{\pm1\}$ for all $i$ and $0<\epsilon<1$.
--
--   **Statement.** If the penalty of the selected coordinate vanishes, $\Lambda_k=0$ (in particular when $\lambda=\beta=0$), then the AdaBoost step
--   $$
--   \eta=\frac12\log\frac{1-\epsilon}{\epsilon}
--   $$
--   minimizes $\eta'\mapsto F(\alpha+\eta'e_k)$ over all $\eta'\in\mathbb R$. This is the step DeepBoost takes: with $\Lambda_k=0$, its three-case step of Figure 2, lines 12–16, reduces to $\eta$.
--
--   Thus DeepBoost is a strict generalization of AdaBoost: the capacity-conscious penalties $\Lambda_j=\lambda r_j+\beta$ only modify the step through the threshold and shift terms $\Lambda_km/(2\epsilon S)$.
-- source:
--   Cortes, Mohri, Syed, Deep Boosting, ICML 2014 (https://proceedings.mlr.press/v32/cortesb14.pdf), Section 3.2, paragraph after Figure 2: 'For lambda = 0 and beta = 0 and using the exponential surrogate loss, it coincides with AdaBoost ... with precisely the same direction and same step log[sqrt((1-eps_t)/eps_t)]'

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem deepboost_reduces_to_adaboost_step {X : Type*} {m N : ℕ} (hm : 0 < m)
    (x : Fin m → X) (y : Fin m → ℝ) (h : Fin N → X → ℝ) (Λ : Fin N → ℝ)
    (α : Fin N → ℝ) (k : Fin N) (hΛ : Λ k = 0)
    (hpm : ∀ i, y i * h k (x i) = 1 ∨ y i * h k (x i) = -1) :
    let f : (Fin N → ℝ) → Fin m → ℝ := fun α i => ∑ j, α j * h j (x i)
    let F : (Fin N → ℝ) → ℝ := fun α => (1 / m) * (∑ i, Real.exp (1 - y i * f α i)) +
      ∑ j, Λ j * |α j|
    let S : ℝ := ∑ i, Real.exp (1 - y i * f α i)
    let D : Fin m → ℝ := fun i => Real.exp (1 - y i * f α i) / S
    let ε : ℝ := (1 / 2) * (1 - ∑ i, D i * (y i * h k (x i)))
    0 < ε → ε < 1 →
    ∀ η' : ℝ, F (α + ((1 / 2) * Real.log ((1 - ε) / ε)) • Pi.single k 1) ≤
      F (α + η' • Pi.single k 1) := by sorry

end FoundationsML.MultiClass
