-- Prove2me | Theorems.hex_0c.hex_e5.Thm_FoundationsML_ModelSelection_phi_loss_half_ge_phi_zero
-- name    : FoundationsML.ModelSelection.phi_loss_half_ge_phi_zero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:40:41.53803+00:00
-- url     : https://prove2.me/theorems/0ce58963-df42-5d39-aacb-ebc21cf57918
-- title:
--   $\tfrac12\Phi(-u)+\tfrac12\Phi(u)\ge\Phi(0)$ for convex $\Phi$
-- statement:
--   When $\eta(x)=\tfrac12$, the point $u=0$ minimizes the pointwise $\Phi$-loss (Section 4.7).
--
--   Let $\Phi:\mathbb R\to\mathbb R$ be convex. For the pointwise $\Phi$-loss $L_\Phi(x,u)=\eta(x)\Phi(-u)+(1-\eta(x))\Phi(u)$ at a point $x$ with $\eta(x)=\frac12$, we have for every $u\in\mathbb R$
--   $$L_\Phi(x,u)=\tfrac12\Phi(-u)+\big(1-\tfrac12\big)\Phi(u)\ \ge\ \Phi(0)=L_\Phi(x,0).$$
--
--   This is the observation in Section 4.7 justifying the choice $h^*_\Phi(x)=0$ for the $\Phi$-Bayes solution whenever $\eta(x)=\frac12$, which is used in Proposition 4.6 to show that $h^*_\Phi(x)=0$ if and only if $h^*(x)=0$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, p. 75 ("When eta(x) = 1/2, L_Phi(x,u) = 1/2[Phi(-u)+Phi(u)], thus, by convexity, L_Phi(x,u) >= Phi(0)")

import Mathlib

namespace FoundationsML.ModelSelection

/-- The case `η(x) = 1/2` in the definition of the Φ-Bayes solution (Mohri, Rostamizadeh &
Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, p. 75): for convex `Φ`,
`L_Φ(x,u) = ½Φ(−u) + ½Φ(u) ≥ Φ(0)` for every `u`, so `h*_Φ(x) = 0` is a valid choice. -/
theorem phi_loss_half_ge_phi_zero (Φ : ℝ → ℝ) (hΦ : ConvexOn ℝ Set.univ Φ) (u : ℝ) :
    Φ 0 ≤ (1 / 2 : ℝ) * Φ (-u) + (1 - 1 / 2 : ℝ) * Φ u := by sorry

end FoundationsML.ModelSelection
