-- Prove2me | Theorems.hex_44.hex_65.Thm_FiniteEnergyPlane_exists_velocity_mem_range_fderiv_of_mem_image
-- name    : FiniteEnergyPlane.exists_velocity_mem_range_fderiv_of_mem_image
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-10T09:28:57.196729+00:00
-- url     : https://prove2.me/theorems/44657714-d48c-5e24-8a6d-e9472f4453b7
-- title:
--   Velocities of curves in a compact piece of an injectively immersed submanifold
-- statement:
--   Let $E,F$ be finite-dimensional real normed spaces, $f:F\to E$ smooth, injective and with injective derivative on an open set $U\subseteq F$, and $K\subseteq U$ compact. Then there is a constant $C$ with the following property. If $c:\mathbb{R}\to E$ is differentiable at $\tau$ with $\dot c(\tau)=c'$, and $c(s)\in f(K)$ for all $s$ near $\tau$, then there are $y\in K$ and $\eta\in F$ with
--   $$f(y)=c(\tau),\qquad Df(y)\eta=c',\qquad \|\eta\|\le C\,\|c'\|.$$
--
--   Role: a curve in $f(K)$ that is differentiable in the ambient space is tangent to the immersed submanifold, with a uniform bound on the tangent vector in the source. The curve $c$ is only assumed differentiable at the single point $\tau$.
--
--   **Formalization Note** "Near $\tau$" is `∀ᶠ s in 𝓝 τ`, and $\dot c(\tau)=c'$ is `HasDerivAt c c' τ`.
-- source:
--   Standard

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Let `f : F → E` be smooth, injective and immersive on an open set `U ⊆ F`, and `K ⊆ U` compact.
There is a constant `C` such that whenever a curve `c` in `E` has derivative `c'` at `τ` and takes values
in `f(K)` near `τ`, there are `y ∈ K` and `η ∈ F` with `f y = c τ`, `Df(y) η = c'` and `‖η‖ ≤ C ‖c'‖`. -/
theorem exists_velocity_mem_range_fderiv_of_mem_image {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, ∀ (c : ℝ → E) (c' : E) (τ : ℝ), HasDerivAt c c' τ → (∀ᶠ s in 𝓝 τ, c s ∈ f '' K) →
      ∃ y ∈ K, ∃ η : F, f y = c τ ∧ fderiv ℝ f y η = c' ∧ ‖η‖ ≤ C * ‖c'‖ := by
  sorry

end FiniteEnergyPlane
