-- Prove2me | Theorems.hex_3e.hex_11.Thm_FoundationsML_ModelSelection_regularized_objective_tends_to_erm_as_lambda_to_zero
-- name    : FoundationsML.ModelSelection.regularized_objective_tends_to_erm_as_lambda_to_zero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:53:13.015282+00:00
-- url     : https://prove2.me/theorems/3e1112af-e279-5e0e-8253-3044f4883287
-- title:
--   Regularization with $\lambda\to0^+$ recovers ERM: $\inf_h F+\lambda R\to\inf_h F$ and $F(h_\lambda)\to\inf_h F$
-- statement:
--   As the regularization parameter tends to zero, regularization-based learning reduces to ERM (Section 4.6).
--
--   Let $H$ be a nonempty hypothesis set, $F:H\to\mathbb R$ an objective bounded below (for instance the empirical error $\widehat R_S$, or an empirical surrogate loss), and $R:H\to[0,\infty)$ a nonnegative regularization term. Then:
--
--   1. The optimal regularized objective converges to the ERM optimum: $$\lim_{\lambda\to0^+}\ \inf_{h\in H}\big(F(h)+\lambda R(h)\big)=\inf_{h\in H}F(h),$$ and the identity also holds at $\lambda=0$, i.e. the limit is taken over $\lambda\ge0$.
--   2. If, for each $\lambda>0$, $h_\lambda\in H$ minimizes $F+\lambda R$ over $H$, then $$\lim_{\lambda\to0^+}F(h_\lambda)=\inf_{h\in H}F(h).$$
--
--   This makes precise the remark of Section 4.6 that "for $\lambda$ close or equal to zero, the regularization term has no effect and the algorithm coincides with ERM": the regularized solutions are asymptotically empirical risk minimizers.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.6 Regularization-based algorithms, remark on lambda close or equal to zero (p. 73)

import Mathlib

open Filter Topology

namespace FoundationsML.ModelSelection

/-- Regularization with `λ → 0` recovers ERM (Mohri, Rostamizadeh & Talwalkar, *Foundations of
Machine Learning*, 2nd ed., 2018, Section 4.6, p. 73): for an objective `F` bounded below and a
regularizer `R ≥ 0`, `inf_h (F h + λ R h) → inf_h F h` as `λ → 0⁺`, and the objective value
`F(h_λ)` of any minimizer `h_λ` of `F + λ R` converges to the ERM optimum `inf_h F h`. -/
theorem regularized_objective_tends_to_erm_as_lambda_to_zero {α : Type} [Nonempty α] (F R : α → ℝ) (hF : BddBelow (Set.range F))
    (hR : ∀ h, 0 ≤ R h) :
    Tendsto (fun lam : ℝ => ⨅ h, (F h + lam * R h)) (𝓝[≥] 0) (𝓝 (⨅ h, F h)) ∧
    ∀ hl : ℝ → α, (∀ lam : ℝ, 0 < lam → ∀ g, F (hl lam) + lam * R (hl lam) ≤ F g + lam * R g) →
      Tendsto (fun lam : ℝ => F (hl lam)) (𝓝[>] 0) (𝓝 (⨅ h, F h)) := by sorry

end FoundationsML.ModelSelection
