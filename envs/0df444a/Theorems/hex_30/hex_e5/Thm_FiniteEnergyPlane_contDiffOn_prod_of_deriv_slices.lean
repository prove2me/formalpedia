-- Prove2me | Theorems.hex_30.hex_e5.Thm_FiniteEnergyPlane_contDiffOn_prod_of_deriv_slices
-- name    : FiniteEnergyPlane.contDiffOn_prod_of_deriv_slices
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-10T11:15:59.169487+00:00
-- url     : https://prove2.me/theorems/30e58a29-3387-55f3-83a1-1fcb36915509
-- title:
--   Joint smoothness on an interval times a convex set from smooth slices and parameter derivatives
-- statement:
--   Let $V$ be a real normed space, $X$ a real Banach space, $I\subseteq\mathbb{R}$ open and $S\subseteq V$ convex with nonempty interior. Let $G_k:\mathbb{R}\times V\to X$, $k\in\mathbb{N}$, be maps such that
--
--   * $G_k(\tau,\cdot)$ is $C^\infty$ on $S$ for every $k$ and every $\tau\in I$;
--   * $(\tau,x)\mapsto D_x^aG_k(\tau,x)$ is continuous on $I\times S$ for all $k,a\in\mathbb{N}$;
--   * $\partial_\tau G_k=G_{k+1}$ on $I\times S$ for every $k$.
--
--   Then $G_0$ is of class $C^n$ on $I\times S$ for every $n\in\mathbb{N}$.
--
--   Role: turns separate control of the parameter derivatives and of the space derivatives of a family of maps into joint smoothness, including at boundary points of $S$ (for instance a closed disk).
--
--   **Formalization Note** $D_x^a$ is `iteratedFDerivWithin ℝ a · S`, $\partial_\tau$ is `HasDerivAt`, and the conclusion is `ContDiffOn ℝ n (G 0) (I ×ˢ S)`. The universe of $X$ is at least that of $V$.
-- source:
--   Standard

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Basic

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Joint smoothness from partial information, up to the boundary of a convex set. Let `I ⊆ ℝ` be
open, `S ⊆ V` convex with nonempty interior, and `G k : ℝ × V → X`, `k ∈ ℕ`, with `X` complete. If the
slices of every `G k` are smooth on `S`, all their derivatives within `S` are jointly continuous on
`I × S`, and `∂(G k)/∂τ = G (k+1)` on `I × S`, then `G 0` is `Cⁿ` on `I × S` for every `n`. -/
theorem contDiffOn_prod_of_deriv_slices.{v, w} {V : Type v} {X : Type (max v w)}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {I : Set ℝ} (hI : IsOpen I)
    {S : Set V} (hS : Convex ℝ S) (hS' : (interior S).Nonempty) (G : ℕ → ℝ × V → X)
    (h1 : ∀ k, ∀ τ ∈ I, ContDiffOn ℝ ∞ (fun x => G k (τ, x)) S)
    (h2 : ∀ k a : ℕ, ContinuousOn
      (fun p : ℝ × V => iteratedFDerivWithin ℝ a (fun x => G k (p.1, x)) S p.2) (I ×ˢ S))
    (h3 : ∀ k, ∀ p ∈ I ×ˢ S, HasDerivAt (fun τ => G k (τ, p.2)) (G (k + 1) p) p.1) (n : ℕ) :
    ContDiffOn ℝ n (G 0) (I ×ˢ S) := by
  sorry

end FiniteEnergyPlane
