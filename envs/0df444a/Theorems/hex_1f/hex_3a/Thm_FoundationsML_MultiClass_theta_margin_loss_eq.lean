-- Prove2me | Theorems.hex_1f.hex_3a.Thm_FoundationsML_MultiClass_theta_margin_loss_eq
-- name    : FoundationsML.MultiClass.theta_margin_loss_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:08:14.669046+00:00
-- url     : https://prove2.me/theorems/1f3a3c77-7f3b-5686-810f-34a98d539ece
-- title:
--   $\Phi_\rho(\rho_{2\rho,h}) = \Phi_\rho(\rho_h)$ and $\rho_{\theta,h}\le\rho_h$
-- statement:
--   This is the $\theta$-margin step in the proof of the multi-class margin bound (Theorem 9.2).
--
--   Let $\mathcal Y$ be a finite label set with at least two elements, let $h:\mathcal X\times\mathcal Y\to\mathbb R$ be a scoring function, and let $\rho>0$. For $\theta>0$ the book defines the $\theta$-margin
--   $$
--   \rho_{\theta,h}(x,y)=\min_{y'\in\mathcal Y}\bigl(h(x,y)-h(x,y')+\theta\,1_{y'=y}\bigr),
--   $$
--   and the usual margin is $\rho_h(x,y)=h(x,y)-\max_{y'\neq y}h(x,y')$. Let $\Phi_\rho$ be the margin loss: $\Phi_\rho(u)=1$ for $u\le 0$, $\Phi_\rho(u)=1-u/\rho$ for $0\le u\le\rho$, and $\Phi_\rho(u)=0$ for $u\ge\rho$. Then for every labeled example $(x,y)$:
--
--   1. $\rho_{2\rho,h}(x,y)\le\rho_h(x,y)$;
--   2. $$\Phi_\rho\bigl(\rho_{2\rho,h}(x,y)\bigr)=\Phi_\rho\bigl(\rho_h(x,y)\bigr).$$
--
--   The first part gives $1_{\rho_h(x,y)\le 0}\le 1_{\rho_{\theta,h}(x,y)\le 0}$, so the generalization error is bounded by the $\theta$-margin risk. The second part shows that, for $\theta=2\rho$, the empirical $\Phi_\rho$-loss of the $\theta$-margin equals the empirical margin loss $\widehat R_{S,\rho}(h)$. Together these let the bound for the class $\{\Phi_\rho\circ\rho_{\theta,h}\}$ be read as a bound on $R(h)$ in terms of $\widehat R_{S,\rho}(h)$.
--
--   **Formalization Note.** $\rho_{2\rho,h}$ is written as an infimum `⨅ y'` over the finite type $\mathcal Y$, which is the minimum. $\rho_h$ is the platform's `MarginFunction` (a real `sSup` over $y'\neq y$) and $\Phi_\rho$ is `MarginLossFunction`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, p. 217 (PDF p. 234), proof of Theorem 9.2: definition of rho_{theta,h}, the inequality rho_{theta,h} <= rho_h, and 'Fixing theta = 2 rho, we observe that Phi_rho(rho_{theta,h}(x_i,y_i)) = Phi_rho(rho_h(x_i,y_i))'.

import Definitions.hex_5b.hex_e5.Def_FoundationsML_MultiClass_MarginFunction_v2
import Definitions.hex_d6.hex_82.Def_FoundationsML_MultiClass_MarginLossFunction

namespace FoundationsML.MultiClass
theorem theta_margin_loss_eq {X Y : Type*} [Fintype Y] [DecidableEq Y] [Nontrivial Y]
    (h : X × Y → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (x : X) (y : Y) :
    (⨅ y' : Y, (h (x, y) - h (x, y') + 2 * ρ * (if y' = y then 1 else 0)))
        ≤ MarginFunction h x y ∧
    MarginLossFunction ρ (⨅ y' : Y, (h (x, y) - h (x, y') + 2 * ρ * (if y' = y then 1 else 0)))
        = MarginLossFunction ρ (MarginFunction h x y) := by sorry

end FoundationsML.MultiClass
