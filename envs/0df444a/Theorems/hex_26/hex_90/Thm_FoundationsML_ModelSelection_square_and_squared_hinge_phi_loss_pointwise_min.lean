-- Prove2me | Theorems.hex_26.hex_90.Thm_FoundationsML_ModelSelection_square_and_squared_hinge_phi_loss_pointwise_min
-- name    : FoundationsML.ModelSelection.square_and_squared_hinge_phi_loss_pointwise_min
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:19:11.148088+00:00
-- url     : https://prove2.me/theorems/2690ea3f-3333-4cc1-b87d-d7281d75510f
-- title:
--   Square and squared hinge losses: $\min_uL_\Phi(x,u)=4\eta(1-\eta)$ at $u=2\eta-1$
-- statement:
--   The minimal pointwise square and squared-hinge losses (Section 4.7, Exercises 4.2–4.3).
--
--   Let $\eta\in[0,1]$ be the value $\eta(x)$ of the conditional label probability at a point $x$, and recall $L_\Phi(x,u)=\eta\,\Phi(-u)+(1-\eta)\,\Phi(u)$.
--
--   1. For the square loss $\Phi(u)=(1+u)^2$ and every $u\in\mathbb R$, $$L_\Phi(x,u)=\eta(1-u)^2+(1-\eta)(1+u)^2\ \ge\ 4\eta(1-\eta).$$
--   2. Equality holds at $u=2\eta-1$.
--   3. For the squared hinge loss $\Phi(u)=\max(0,1+u)^2$ and every $u\in\mathbb R$, $$L_\Phi(x,u)=\eta\max(0,1-u)^2+(1-\eta)\max(0,1+u)^2\ \ge\ 4\eta(1-\eta).$$
--   4. Equality again holds at $u=2\eta-1$.
--
--   Thus for both losses $h^*_\Phi(x)=2\eta(x)-1=2h^*(x)$, which has the sign of the Bayes score $h^*(x)=\eta(x)-\frac12$ as Proposition 4.6 predicts, and $L_\Phi(x,h^*_\Phi(x))=4\eta(x)(1-\eta(x))$. Since $\Phi(0)=1$, the gap is $\Phi(0)-L_\Phi(x,h^*_\Phi(x))=(2\eta-1)^2=4|h^*(x)|^2$. This is exactly the assumption of Theorem 4.7 with $s=2$ and $c=\frac12$ asked for in Exercises 4.2 and 4.3 (see `square_loss_surrogate_condition` and `squared_hinge_loss_surrogate_condition`).
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, definition of h*_Phi (p. 75) and Exercises 4.2-4.3 (p. 78)

import Mathlib

namespace FoundationsML.ModelSelection

/-- The Φ-Bayes solutions of the square loss `Φ(u) = (1 + u)^2` and of the squared hinge loss
`Φ(u) = max(0, 1 + u)^2` (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*,
2nd ed., 2018, Section 4.7 and Exercises 4.2–4.3, pp. 75–78): for `η ∈ [0,1]`, both pointwise
Φ-losses `η Φ(−u) + (1 − η) Φ(u)` have minimum `4 η (1 − η)`, attained at `u = 2η − 1`. -/
theorem square_and_squared_hinge_phi_loss_pointwise_min (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    (∀ u : ℝ, 4 * η * (1 - η) ≤ η * (1 + -u) ^ 2 + (1 - η) * (1 + u) ^ 2) ∧
      η * (1 + -(2 * η - 1)) ^ 2 + (1 - η) * (1 + (2 * η - 1)) ^ 2 = 4 * η * (1 - η) ∧
      (∀ u : ℝ, 4 * η * (1 - η) ≤
        η * (max 0 (1 + -u)) ^ 2 + (1 - η) * (max 0 (1 + u)) ^ 2) ∧
      η * (max 0 (1 + -(2 * η - 1))) ^ 2 + (1 - η) * (max 0 (1 + (2 * η - 1))) ^ 2 =
        4 * η * (1 - η) := by sorry

end FoundationsML.ModelSelection
