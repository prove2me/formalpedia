-- Prove2me | Theorems.hex_13.hex_c3.Thm_StochOptCoupling_lemma_4
-- name    : StochOptCoupling.lemma_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:07.238339+00:00
-- url     : https://prove2.me/theorems/13c3aa3b-6d1e-5d91-9e9c-0630c7cbb11c
-- title:
--   Lemma 4 — for a usc concave f on a full-dimensional compact convex X ⊂ ℝⁿ, a.e. x lies in the relative interior of its contact set R_{h^x}
-- statement:
--   Let $X\subset\mathbb R^n$ be a full-dimensional compact convex set and $f$ an upper semicontinuous concave function on $X$. For Lebesgue-almost every $x\in X$, $f$ is differentiable at $x$ and $x$ lies in the relative interior of $R_{h^x}=\{y\in X:f(y)=h^x(y)\}$. Here $h^x(y)=f(x)+\langle\nabla f(x),y-x\rangle$ is the supporting hyperplane of $f$ at $x$.
--
--   Differences from the source:
--   - encoding: f : X → ℝ usc and concave → f : ℝⁿ → ℝ with ConcaveOn ℝ X f and UpperSemicontinuousOn f X; reason: values off X do not enter: differentiability at interior points depends only on values in X, and the boundary of a convex set is Lebesgue-null
--   - reading: "for each differentiability point x … for Lebesgue-a.e. x ∈ X, x ∈ ri(R_{h^x})" → for Lebesgue-a.e. x ∈ X, f is differentiable at x and x ∈ intrinsicInterior ℝ R_{h^x}; reason: h^x is defined only at differentiability points, so the statement presupposes that a.e. x is one (true for concave f by Rademacher-type results)
-- source:
--   Frank Yang and Kai Hao Yang, Stochastic Optimization and Coupling, arXiv:2603.11448v1, Lemma 4, p. 51 (PDF 51)

import Mathlib

open MeasureTheory

namespace StochOptCoupling

/-- **Lemma 4** (arXiv:2603.11448v1, Lemma 4, p. 51). Let `X ⊂ ℝⁿ` be a full-dimensional compact
convex set and `f` an upper semicontinuous concave function on `X`. For Lebesgue-a.e. `x ∈ X`, `f` is
differentiable at `x` and `x` lies in the relative interior of `R_{h^x} = {y ∈ X : f(y) = h^x(y)}`,
where `h^x(y) = f(x) + ⟨∇f(x), y - x⟩` is the supporting hyperplane of `f` at `x`. -/
theorem lemma_4 {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (hKc : IsCompact K)
    (hKconv : Convex ℝ K) (hKint : (interior K).Nonempty)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hfc : ConcaveOn ℝ K f) (hfu : UpperSemicontinuousOn f K) :
    ∀ᵐ x ∂(volume.restrict K), DifferentiableAt ℝ f x ∧
      x ∈ intrinsicInterior ℝ {y | y ∈ K ∧ f y = f x + inner ℝ (gradient f x) (y - x)} := by sorry

end StochOptCoupling
