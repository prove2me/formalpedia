-- Prove2me | Theorems.hex_1f.hex_04.Thm_FoundationsML_ModelSelection_square_losses_zhang_condition_equality
-- name    : FoundationsML.ModelSelection.square_losses_zhang_condition_equality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:33:56.459293+00:00
-- url     : https://prove2.me/theorems/1f04609d-b518-5f58-874d-8cc2a588a681
-- title:
--   Square and squared hinge losses: Zhang condition holds with equality for $s=2$, $c=\frac12$
-- statement:
--   For the square and squared hinge losses, Zhang's condition in Theorem 4.7 is an identity with $s=2$, $c=\frac12$, so this constant is optimal at every point.
--
--   Theorem 4.7 assumes that, for some $s\ge1$ and $c>0$,
--   $$|h^*(x)|^s\le c^s\big(\Phi(0)-L_\Phi(x,h^*_\Phi(x))\big),\qquad(\star)$$
--   where $h^*(x)=\eta(x)-\frac12$, $L_\Phi(x,u)=\eta(x)\Phi(-u)+(1-\eta(x))\Phi(u)$, and $h^*_\Phi(x)$ minimizes $L_\Phi(x,\cdot)$. Exercises 4.2 and 4.3 ask to show that the theorem applies with $s=2$ and $c=\frac12$ to the square loss $\Phi(u)=(1+u)^2$ and to the squared hinge loss $\Phi(u)=\max(0,1+u)^2$. This theorem shows more:
--
--   1. **Square loss.** For every $\eta(x)\in[0,1]$ and every minimizer $u$ of $L_\Phi(x,\cdot)$, $$|\eta(x)-\tfrac12|^2=\big(\tfrac12\big)^2\big(L_\Phi(x,0)-L_\Phi(x,u)\big).$$
--   2. **Squared hinge loss.** The same identity holds.
--   3. **Optimality.** For every $0\le c<\frac12$ and every $\eta\in[0,1]$ with $\eta\ne\frac12$, condition $(\star)$ with $s=2$ fails at the minimizer $u=2\eta-1$, for both losses: $c^2(L_\Phi(0)-L_\Phi(u))<|\eta-\frac12|^2$.
--
--   Thus $c=\frac12$ is the best possible constant for these losses, and the resulting bound of Theorem 4.7, $R(h)-R^*\le(\mathcal L_\Phi(h)-\mathcal L^*_\Phi)^{1/2}$, cannot be improved through $(\star)$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Theorem 4.7 (p. 76) and Exercises 4.2-4.3 (s = 2, c = 1/2 for the square and squared hinge losses, p. 78)

import Mathlib
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore

namespace FoundationsML.ModelSelection

/-- For the square loss `(1 + u)²` and the squared hinge loss `max(0, 1 + u)²`, the condition of
Theorem 4.7 with `s = 2`, `c = 1/2` (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine
Learning*, 2nd ed., 2018, Exercises 4.2–4.3, p. 78) holds with equality,
`|h*(x)|² = (1/2)² (Φ(0) − L_Φ(x, h*_Φ(x)))`. Hence no `c < 1/2` works at any `η(x) ≠ 1/2`. -/
theorem square_losses_zhang_condition_equality :
    (∀ {X : Type} (η : X → ℝ) (x : X), η x ∈ Set.Icc (0 : ℝ) 1 → ∀ u : ℝ,
      (∀ v, PhiLossPointwise η (fun t => (1 + t) ^ 2) x u ≤
        PhiLossPointwise η (fun t => (1 + t) ^ 2) x v) →
      |BayesScore η x| ^ (2 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) *
        (PhiLossPointwise η (fun t => (1 + t) ^ 2) x 0 -
          PhiLossPointwise η (fun t => (1 + t) ^ 2) x u)) ∧
    (∀ {X : Type} (η : X → ℝ) (x : X), η x ∈ Set.Icc (0 : ℝ) 1 → ∀ u : ℝ,
      (∀ v, PhiLossPointwise η (fun t => (max 0 (1 + t)) ^ 2) x u ≤
        PhiLossPointwise η (fun t => (max 0 (1 + t)) ^ 2) x v) →
      |BayesScore η x| ^ (2 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) *
        (PhiLossPointwise η (fun t => (max 0 (1 + t)) ^ 2) x 0 -
          PhiLossPointwise η (fun t => (max 0 (1 + t)) ^ 2) x u)) ∧
    (∀ c : ℝ, 0 ≤ c → c < 1 / 2 → ∀ η₀ : ℝ, η₀ ∈ Set.Icc (0 : ℝ) 1 → η₀ ≠ 1 / 2 →
      c ^ (2 : ℝ) * (PhiLossPointwise (fun _ : Unit => η₀) (fun t => (1 + t) ^ 2) () 0 -
          PhiLossPointwise (fun _ : Unit => η₀) (fun t => (1 + t) ^ 2) () (2 * η₀ - 1)) <
        |BayesScore (fun _ : Unit => η₀) ()| ^ (2 : ℝ) ∧
      c ^ (2 : ℝ) * (PhiLossPointwise (fun _ : Unit => η₀) (fun t => (max 0 (1 + t)) ^ 2) () 0 -
          PhiLossPointwise (fun _ : Unit => η₀) (fun t => (max 0 (1 + t)) ^ 2) ()
            (2 * η₀ - 1)) <
        |BayesScore (fun _ : Unit => η₀) ()| ^ (2 : ℝ)) := by sorry

end FoundationsML.ModelSelection
