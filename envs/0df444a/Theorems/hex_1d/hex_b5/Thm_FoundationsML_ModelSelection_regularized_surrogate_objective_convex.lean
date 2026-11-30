-- Prove2me | Theorems.hex_1d.hex_b5.Thm_FoundationsML_ModelSelection_regularized_surrogate_objective_convex
-- name    : FoundationsML.ModelSelection.regularized_surrogate_objective_convex
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:10:22.315475+00:00
-- url     : https://prove2.me/theorems/1db58267-f62e-4f43-ad94-3cd9c1f6c000
-- title:
--   Regularized surrogate objective $\frac1m\sum_i\Phi(-y_i\langle w,\Psi(x_i)\rangle)+\lambda\|w\|^p$ is convex
-- statement:
--   Convexity of regularized empirical surrogate-loss minimization (Section 4.6).
--
--   Let $E$ be a real inner product space, $\Psi:X\to E$ a feature map, and consider the linear hypotheses $h_w(x)=\langle w,\Psi(x)\rangle$, $w\in E$. Let $\Phi:\mathbb R\to\mathbb R$ be convex, let $((x_1,y_1),\dots,(x_m,y_m))$ be a labeled sample with real labels, let $\lambda\ge0$ and $p\ge1$. Then the regularized objective
--   $$F(w)=\frac1m\sum_{i=1}^m\Phi\big(-y_i\,h_w(x_i)\big)+\lambda\,\|w\|^p$$
--   is a convex function of $w$ on $E$.
--
--   Section 4.6 explains that regularization-based algorithms minimize $\widehat R_S(h)+\lambda R(h)$ with a regularizer $R(h)=\|h\|^p$, $p\ge1$, which is convex since any norm is convex. Replacing the non-convex empirical zero-one term by the empirical value of a convex surrogate makes the whole optimization problem convex, and therefore efficiently solvable. This theorem is that statement for linear hypothesis sets $H_\gamma=\{x\mapsto w\cdot\Psi(x):\|w\|\le\gamma\}$.
--
--   **Formalization Note.** Labels $y_i$ are arbitrary reals (in classification, $y_i\in\{-1,+1\}$). The power $\|w\|^p$ is a real power (`rpow`).
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.6 (Regularization-based algorithms), pp. 72-73: 'When the regularization term is ||h||^p ... it is a convex function of h ... The resulting optimization problem is then convex'

import Mathlib

namespace FoundationsML.ModelSelection

/-- Section 4.6 (regularization-based algorithms; Mohri, Rostamizadeh & Talwalkar, *Foundations of
Machine Learning*, 2nd ed., 2018, p. 73): for linear hypotheses `h_w(x) = ⟪w, Ψ(x)⟫`, a convex
surrogate `Φ`, `λ ≥ 0` and the regularizer `‖w‖^p` with `p ≥ 1`, the regularized empirical
surrogate objective `(1/m) Σ_i Φ(−y_i h_w(x_i)) + λ ‖w‖^p` is convex in `w`. -/
theorem regularized_surrogate_objective_convex {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Ψ : X → E) (Φ : ℝ → ℝ) (hΦ : ConvexOn ℝ Set.univ Φ) (m : ℕ) (x : Fin m → X)
    (y : Fin m → ℝ) (lam : ℝ) (hlam : 0 ≤ lam) (p : ℝ) (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun w : E =>
      (1 / (m : ℝ)) * ∑ i, Φ (-(y i * inner ℝ w (Ψ (x i)))) + lam * ‖w‖ ^ p) := by sorry

end FoundationsML.ModelSelection
