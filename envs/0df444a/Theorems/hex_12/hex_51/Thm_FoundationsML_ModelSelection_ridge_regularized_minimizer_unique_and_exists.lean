-- Prove2me | Theorems.hex_12.hex_51.Thm_FoundationsML_ModelSelection_ridge_regularized_minimizer_unique_and_exists
-- name    : FoundationsML.ModelSelection.ridge_regularized_minimizer_unique_and_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:55:40.811762+00:00
-- url     : https://prove2.me/theorems/125116c5-ea47-5be5-9932-3c5a74a5a1b8
-- title:
--   Convex $F$ plus $\lambda\|h\|^2$: the regularized minimizer is unique, and exists in finite dimension
-- statement:
--   Regularization with a squared Hilbert norm makes the convex surrogate problem well posed (Section 4.6).
--
--   Section 4.6 notes that the regularization term $R(h)$ is typically an increasing function of $\|h\|$ for $H$ a subset of a Hilbert space. When the empirical zero-one loss is replaced by a convex surrogate, "the resulting optimization problem is then convex and therefore admits more efficient solutions". For the common choice $R(h)=\|h\|^2$ this theorem shows that the problem is well posed.
--
--   Let $E$ be a real inner product space, $F:E\to\mathbb R$ convex (e.g. the empirical value of a convex surrogate loss), and $\lambda>0$. Consider the regularized objective
--   $$G(h)=F(h)+\lambda\|h\|^2 .$$
--
--   1. **Uniqueness.** $G$ has at most one minimizer: if $h_1$ and $h_2$ both minimize $G$ over $E$, then $h_1=h_2$.
--   2. **Existence.** If $E$ is finite-dimensional and $F$ is continuous and bounded below, then $G$ attains its minimum on $E$.
--
--   So in the finite-dimensional case the regularized solution $h_\lambda=\operatorname{argmin}_h F(h)+\lambda\|h\|^2$ is a well-defined single hypothesis.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.6 Regularization-based algorithms, convex regularized objective with norm-based regularizer (p. 73)

import Mathlib

open Filter Topology

namespace FoundationsML.ModelSelection

/-- Regularized convex objectives with squared-norm regularizer (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, Section 4.6, p. 73): in a real inner product
space, for convex `F` and `λ > 0` the objective `F(h) + λ‖h‖²` has at most one minimizer; if the
space is finite-dimensional and `F` is continuous and bounded below, a minimizer exists. -/
theorem ridge_regularized_minimizer_unique_and_exists {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → ℝ) (hF : ConvexOn ℝ Set.univ F) (lam : ℝ) (hlam : 0 < lam) :
    (∀ h₁ h₂ : E, (∀ g, F h₁ + lam * ‖h₁‖ ^ 2 ≤ F g + lam * ‖g‖ ^ 2) →
      (∀ g, F h₂ + lam * ‖h₂‖ ^ 2 ≤ F g + lam * ‖g‖ ^ 2) → h₁ = h₂) ∧
    ([FiniteDimensional ℝ E] → Continuous F → BddBelow (Set.range F) →
      ∃ h : E, ∀ g, F h + lam * ‖h‖ ^ 2 ≤ F g + lam * ‖g‖ ^ 2) := by sorry

end FoundationsML.ModelSelection
