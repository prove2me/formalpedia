-- Prove2me | Theorems.hex_41.hex_dc.Thm_FoundationsML_ModelSelection_phi_loss_minimizer_of_balanced_subgradients
-- name    : FoundationsML.ModelSelection.phi_loss_minimizer_of_balanced_subgradients
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:47:29.520141+00:00
-- url     : https://prove2.me/theorems/41dc64c8-2512-5309-84b0-3140c046f6c7
-- title:
--   Balanced subgradients $\eta v_1=(1-\eta)v_2$ certify a minimizer of $L_\Phi(x,\cdot)$ (Eq. 4.11)
-- statement:
--   Balanced subgradients certify a minimizer of the pointwise $\Phi$-loss (Eq. (4.11)).
--
--   Let $\Phi:\mathbb R\to\mathbb R$, let $\eta\in[0,1]$ (the value $\eta(x)$ of the conditional label probability at a point $x$), and consider the pointwise $\Phi$-loss
--   $$L_\Phi(x,w)=\eta\,\Phi(-w)+(1-\eta)\,\Phi(w),\qquad w\in\mathbb R.$$
--   Let $u\in\mathbb R$, and suppose $v_1$ is a subgradient of $\Phi$ at $-u$ and $v_2$ is a subgradient of $\Phi$ at $u$, i.e. $\Phi(w)\ge\Phi(-u)+v_1(w+u)$ and $\Phi(w)\ge\Phi(u)+v_2(w-u)$ for all $w$. If
--   $$\eta\,v_1=(1-\eta)\,v_2,$$
--   then $u$ minimizes $L_\Phi(x,\cdot)$: for every $w\in\mathbb R$,
--   $$L_\Phi(x,u)\le L_\Phi(x,w).$$
--
--   In the proof of Proposition 4.6, a point $u^*$ minimizes $u\mapsto L_\Phi(x,u)$ iff $0\in\partial L_\Phi(x,u^*)$, which is expressed by the balance condition (4.11). This theorem is the direction of that characterization stating that (4.11) is sufficient for optimality.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, proof of Proposition 4.6, p. 76, Eq. (4.11)

import Mathlib

namespace FoundationsML.ModelSelection

/-- Sufficiency of the optimality condition (4.11) (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, proof of Proposition 4.6, p. 76): if
`v₁ ∈ ∂Φ(−u)`, `v₂ ∈ ∂Φ(u)` and `η v₁ = (1 − η) v₂` with `η ∈ [0,1]`, then `u` minimizes
`w ↦ L_Φ(x,w) = η Φ(−w) + (1 − η) Φ(w)`. -/
theorem phi_loss_minimizer_of_balanced_subgradients (Φ : ℝ → ℝ) (η u v₁ v₂ : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (hv₁ : ∀ w, Φ (-u) + v₁ * (w - (-u)) ≤ Φ w) (hv₂ : ∀ w, Φ u + v₂ * (w - u) ≤ Φ w)
    (hbal : η * v₁ = (1 - η) * v₂) :
    ∀ w, η * Φ (-u) + (1 - η) * Φ u ≤ η * Φ (-w) + (1 - η) * Φ w := by sorry

end FoundationsML.ModelSelection
