-- Prove2me | Theorems.hex_0a.hex_1e.Thm_FoundationsML_ModelSelection_logistic_phi_loss_pointwise_min
-- name    : FoundationsML.ModelSelection.logistic_phi_loss_pointwise_min
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:45:58.799951+00:00
-- url     : https://prove2.me/theorems/0a1e5dc8-db5c-5432-a674-a7451c4df660
-- title:
--   Logistic loss: $\min_u L_\Phi(x,u)=H_2(\eta)$, attained at $u=\log\frac\eta{1-\eta}$
-- statement:
--   The minimal pointwise logistic loss is the binary entropy (Section 4.7).
--
--   Let $\Phi(u)=\log_2(1+e^u)$ be the logistic loss and let $\eta\in[0,1]$ be the value $\eta(x)$ of the conditional label probability at a point $x$. Write
--   $$H_2(\eta)=-\eta\log_2\eta-(1-\eta)\log_2(1-\eta)$$
--   for the binary entropy, with the convention $0\log_2 0=0$. Then:
--
--   1. for every $u\in\mathbb R$, $$L_\Phi(x,u)=\eta\log_2(1+e^{-u})+(1-\eta)\log_2(1+e^{u})\ \ge\ H_2(\eta);$$
--   2. if $0<\eta<1$, equality holds at $$u^*=h^*_\Phi(x)=\log\frac{\eta}{1-\eta}.$$
--
--   The $\Phi$-Bayes solution $\log\frac{\eta}{1-\eta}$ has the sign of $h^*(x)=\eta-\frac12$, as Proposition 4.6 predicts, and $L_\Phi(x,h^*_\Phi(x))=H_2(\eta(x))$. This is the computation behind the book's claim that the logistic loss satisfies the assumption of Theorem 4.7 with $s=2$ and $c=\frac1{\sqrt2}$: since $\Phi(0)=1$, that assumption reads $|\eta-\frac12|^2\le\frac12\,(1-H_2(\eta))$ (see `logistic_loss_surrogate_condition`).
--
--   **Formalization Note** The logarithm is `Real.logb 2`. Lean's convention `Real.log 0 = 0` gives $0\log_2 0=0$ at the endpoints $\eta\in\{0,1\}$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, definition of h*_Phi (p. 75) and the logistic-loss example after Theorem 4.7 (p. 77)

import Mathlib

namespace FoundationsML.ModelSelection

/-- The Φ-Bayes solution of the logistic loss (Mohri, Rostamizadeh & Talwalkar, *Foundations
of Machine Learning*, 2nd ed., 2018, Section 4.7, p. 77): for `Φ(u) = log₂(1 + e^u)` and
`η ∈ [0,1]`, `L_Φ(x,u) = η log₂(1 + e^{−u}) + (1 − η) log₂(1 + e^u)` is bounded below by the
binary entropy `−η log₂ η − (1 − η) log₂ (1 − η)`, with equality at `u = log(η/(1 − η))`
when `η ∈ (0,1)`. -/
theorem logistic_phi_loss_pointwise_min (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    (∀ u : ℝ, -(η * Real.logb 2 η) - (1 - η) * Real.logb 2 (1 - η) ≤
        η * Real.logb 2 (1 + Real.exp (-u)) + (1 - η) * Real.logb 2 (1 + Real.exp u)) ∧
      (0 < η → η < 1 →
        η * Real.logb 2 (1 + Real.exp (-Real.log (η / (1 - η)))) +
            (1 - η) * Real.logb 2 (1 + Real.exp (Real.log (η / (1 - η)))) =
          -(η * Real.logb 2 η) - (1 - η) * Real.logb 2 (1 - η)) := by sorry

end FoundationsML.ModelSelection
