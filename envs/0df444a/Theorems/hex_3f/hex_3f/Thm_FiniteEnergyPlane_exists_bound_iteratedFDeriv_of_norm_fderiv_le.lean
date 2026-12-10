-- Prove2me | Theorems.hex_3f.hex_3f.Thm_FiniteEnergyPlane_exists_bound_iteratedFDeriv_of_norm_fderiv_le
-- name    : FiniteEnergyPlane.exists_bound_iteratedFDeriv_of_norm_fderiv_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-10T09:29:10.585005+00:00
-- url     : https://prove2.me/theorems/3f3fbeaf-89e7-50e5-8d04-e6f3664fae17
-- title:
--   Interior derivative bounds for pseudoholomorphic maps with bounded gradient
-- statement:
--   Let $E$ be a finite-dimensional real normed space, $J$ a smooth almost complex structure on an open set $O\subseteq E$, $K_0\subseteq O$ compact, $C\in\mathbb{R}$, $K$ a compact subset of the open unit disk $D\subset\mathbb{C}$ and $m\in\mathbb{N}$. There is a constant $M$ such that every $C^1$ map $u:D\to K_0$ that is $J$-holomorphic and satisfies $\|Du\|\le C$ on $D$ also satisfies
--   $$\|D^mu(z)\|\le M\qquad\text{for every }z\in K .$$
--
--   Role: a gradient bound controls all derivatives of pseudoholomorphic maps in the interior, with a constant uniform over all such maps.
--
--   **Formalization Note** $J$-holomorphy is `JHolomorphic.IsJHolomorphicOn J (ball 0 1) u`; $D^m$ is `iteratedFDeriv ℝ m`.
-- source:
--   Wendl, Lectures on Symplectic Field Theory, arXiv:1612.01009, Theorem 2.22 and Proposition 9.1

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Interior estimates of all orders. Let `J` be a smooth almost complex structure on an open set `O`, `K₀ ⊆ O`
compact, `C` a constant, `K` a compact subset of the open unit disk and `m ∈ ℕ`. There is a constant `M` that bounds
`‖Dᵐu‖` on `K` for every `C¹` `J`-holomorphic map `u` of the open unit disk into `K₀` with `‖Du‖ ≤ C`. -/
theorem exists_bound_iteratedFDeriv_of_norm_fderiv_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O K₀ : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (hK₀ : IsCompact K₀) (hK₀O : K₀ ⊆ O) (C : ℝ)
    (K : Set ℂ) (hK : IsCompact K) (hKb : K ⊆ ball 0 1) (m : ℕ) :
    ∃ M : ℝ, ∀ u : ℂ → E, ContDiffOn ℝ 1 u (ball 0 1) →
      JHolomorphic.IsJHolomorphicOn J (ball 0 1) u → Set.MapsTo u (ball 0 1) K₀ →
      (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ u z‖ ≤ C) → ∀ z ∈ K, ‖iteratedFDeriv ℝ m u z‖ ≤ M := by
  sorry

end FiniteEnergyPlane
