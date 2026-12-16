-- Prove2me | Theorems.hex_1d.hex_f6.Thm_Chemotaxis_HigherDim_integral_divergence_eq_zero
-- name    : Chemotaxis.HigherDim.integral_divergence_eq_zero
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:47:55.8661+00:00
-- url     : https://prove2.me/theorems/1df6cd40-938e-57ed-9984-76c3f4c5c3d5
-- title:
--   Zero integrated divergence under a vanishing normal flux
-- statement:
--   Let $n$ be the ambient dimension and let $\Omega\subset\mathbb R^n$ be bounded, connected, and open with smooth boundary. Let $\phi$ be a global smooth defining function with $\Omega=\{x\mid\phi(x)<0\}$ and $\nabla\phi\ne0$ on $\{x\mid\phi(x)=0\}$. Let $F\colon\mathbb R^n\to\mathbb R^n$ be $C^1$ on the closure $\overline\Omega$ and satisfy the zero normal flux condition $F(x)\cdot\nabla\phi(x)=0$ at every $x\in\partial\Omega$. Then
--   $$
--   \int_\Omega \nabla\cdot F(x)\,dx=0,
--   $$
--   where $\nabla\cdot F=\sum_{i=1}^n\partial_{x_i}F_i$, $x_i$ and $F_i$ are the $i$th coordinate and vector component, and $dx$ is Lebesgue measure.
--
--   This identity removes the spatially integrated divergence term when the vector field has no normal flux through the boundary.
-- source:
--   Chemotaxis/HigherDim/Divergence.lean, lines 357-551, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_8c.hex_45.Def_Chemotaxis_HigherDim_SmoothDomain
import Mathlib

set_option maxSynthPendingDepth 3

open MeasureTheory Set Filter Topology Laplacian
open Chemotaxis
open Chemotaxis.HigherDim
open Laplacian InnerProductSpace
open scoped ContDiff

theorem Chemotaxis.HigherDim.integral_divergence_eq_zero {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsSmoothBoundedDomain Ω φ)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffOn ℝ 1 F (closure Ω))
    (hbc : ∀ x ∈ frontier Ω, inner ℝ (F x) (gradient φ x) = 0) :
    (∫ x in Ω, ∑ i : Fin n, (fderiv ℝ F x (EuclideanSpace.single i (1 : ℝ))) i) = 0 := by sorry
