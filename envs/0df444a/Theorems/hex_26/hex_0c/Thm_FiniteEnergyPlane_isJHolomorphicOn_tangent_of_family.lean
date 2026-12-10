-- Prove2me | Theorems.hex_26.hex_0c.Thm_FiniteEnergyPlane_isJHolomorphicOn_tangent_of_family
-- name    : FiniteEnergyPlane.isJHolomorphicOn_tangent_of_family
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-10T09:29:22.514168+00:00
-- url     : https://prove2.me/theorems/260cee81-8b4a-50f5-ad6d-383feefa28ae
-- title:
--   The parameter derivative of a family of holomorphic maps is holomorphic for the tangent structure
-- statement:
--   Let $E$ be a finite-dimensional real normed space, $J$ a smooth almost complex structure on an open set $O\subseteq E$, $\Omega\subseteq\mathbb{C}$, $\tau_0\in\mathbb{R}$, $u:\mathbb{R}\times\mathbb{C}\to E$ and $\xi:\mathbb{C}\to E$. Assume that $u_\tau=u(\tau,\cdot)$ is $J$-holomorphic on $\Omega$ for all $\tau$ near $\tau_0$, that $u_{\tau_0}(\Omega)\subseteq O$, and that for every $z\in\Omega$ the map $\xi$ is differentiable at $z$ and
--   $$\partial_\tau u_\tau(z)\big|_{\tau_0}=\xi(z),\qquad \partial_\tau Du_\tau(z)\big|_{\tau_0}=D\xi(z).$$
--   Then $z\mapsto(u_{\tau_0}(z),\xi(z))$ is holomorphic on $\Omega$ for the tangent almost complex structure
--   $$J^T(x,y)(a,b)=\big(J(x)a,\;J(x)b+DJ(x)[y]\,a\big)$$
--   on $O\times E$.
--
--   Role: infinitesimal deformations of a $J$-holomorphic map through $J$-holomorphic maps are, together with the map, holomorphic for $J^T$.
--
--   **Formalization Note** $J$-holomorphy is `JHolomorphic.IsJHolomorphicOn` (differentiable at every point of $\Omega$ with $\partial_su+J(u)\partial_tu=0$); parameter derivatives are `HasDerivAt` at $\tau_0$.
-- source:
--   Standard; cf. Wendl, Lectures on Symplectic Field Theory, arXiv:1612.01009, Lecture 2

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Let `J` be a smooth almost complex structure on `O ⊆ E` and `u τ` a family of maps that are
`J`-holomorphic on `Ω ⊆ ℂ` for `τ` near `τ₀`, with `u τ₀` taking values in `O` on `Ω`. If at every point of `Ω`
the family has `τ`-derivative `ξ` at `τ₀`, `ξ` is differentiable, and the `z`-derivative of `u τ` has
`τ`-derivative `Dξ` at `τ₀`, then `z ↦ (u τ₀ z, ξ z)` is holomorphic on `Ω` for the tangent structure
`J^T(x, y)(a, b) = (J(x) a, J(x) b + DJ(x)[y] a)`. -/
theorem isJHolomorphicOn_tangent_of_family {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (Ω : Set ℂ) (u : ℝ × ℂ → E) (ξ : ℂ → E) (τ₀ : ℝ)
    (hhol : ∀ᶠ τ in 𝓝 τ₀, JHolomorphic.IsJHolomorphicOn J Ω (fun z => u (τ, z)))
    (hmaps : ∀ z ∈ Ω, u (τ₀, z) ∈ O) (hξ : ∀ z ∈ Ω, DifferentiableAt ℝ ξ z)
    (hder : ∀ z ∈ Ω, HasDerivAt (fun τ => u (τ, z)) (ξ z) τ₀)
    (hder' : ∀ z ∈ Ω, HasDerivAt (fun τ => fderiv ℝ (fun z => u (τ, z)) z) (fderiv ℝ ξ z) τ₀) :
    JHolomorphic.IsJHolomorphicOn
      (fun x : E × E => ((J x.1).comp (ContinuousLinearMap.fst ℝ E E)).prod
        ((J x.1).comp (ContinuousLinearMap.snd ℝ E E) +
          (fderiv ℝ J x.1 x.2).comp (ContinuousLinearMap.fst ℝ E E)))
      Ω (fun z => (u (τ₀, z), ξ z)) := by
  sorry

end FiniteEnergyPlane
