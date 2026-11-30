-- Prove2me | Theorems.hex_35.hex_01.Thm_FoundationsML_ModelSelection_square_loss_surrogate_condition
-- name    : FoundationsML.ModelSelection.square_loss_surrogate_condition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:30:51.150802+00:00
-- url     : https://prove2.me/theorems/3501a486-b9c5-50e4-8dd8-26f3749fc70e
-- title:
--   Square loss satisfies Theorem 4.7's condition with $s=2$, $c=1/2$ (Exercise 4.2)
-- statement:
--   The square loss satisfies the hypothesis of Theorem 4.7 with $s=2$ and $c=\tfrac12$ (Exercise 4.2, pointwise part).
--
--   Let $\Phi(u)=(1+u)^2$. Fix a point $x$ with conditional label probability $\eta(x)$, let $h^*(x)=\eta(x)-\tfrac12$, and let $u\in\mathbb R$ minimize the pointwise square loss
--   $$L_\Phi(x,v)=\eta(x)(1-v)^2+(1-\eta(x))(1+v)^2$$
--   over $v\in\mathbb R$. Then
--   $$|h^*(x)|^2\le\Big(\frac12\Big)^2\Big[L_\Phi(x,0)-L_\Phi(x,u)\Big].$$
--
--   Together with Theorem 4.7, this gives the excess-error bound of Exercise 4.2, $R(h)-R^*\le[L_\Phi(h)-L^*_\Phi]^{1/2}$. The square loss is not monotone, so the version of Theorem 4.7 that applies is `convex_surrogate_bound_of_zero_le`.
--
--   **Formalization Note.** The exponents are real powers (`rpow`), matching the hypothesis `hbound` of Theorem 4.7 with $s=2$, $c=\tfrac12$. No range assumption on $\eta(x)$ is needed, and the minimizer is $u=2\eta(x)-1$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.9, Exercise 4.2, p. 78 (square loss, s = 2, c = 1/2)

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise

namespace FoundationsML.ModelSelection

/-- Exercise 4.2 (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed.,
2018, p. 78), pointwise part: the square loss `Φ(u) = (1 + u)^2` satisfies the assumption of
Theorem 4.7 with `s = 2` and `c = 1/2` for every minimizer of the pointwise Φ-loss. -/
theorem square_loss_surrogate_condition {X : Type*} (η : X → ℝ) (x : X) (u : ℝ)
    (hmin : ∀ v, PhiLossPointwise η (fun t => (1 + t) ^ 2) x u ≤
      PhiLossPointwise η (fun t => (1 + t) ^ 2) x v) :
    |BayesScore η x| ^ (2 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 : ℝ) *
      (PhiLossPointwise η (fun t => (1 + t) ^ 2) x 0 -
        PhiLossPointwise η (fun t => (1 + t) ^ 2) x u) := by sorry

end FoundationsML.ModelSelection
