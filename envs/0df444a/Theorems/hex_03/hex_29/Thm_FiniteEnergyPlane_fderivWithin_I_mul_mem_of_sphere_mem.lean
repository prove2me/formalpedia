-- Prove2me | Theorems.hex_03.hex_29.Thm_FiniteEnergyPlane_fderivWithin_I_mul_mem_of_sphere_mem
-- name    : FiniteEnergyPlane.fderivWithin_I_mul_mem_of_sphere_mem
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T15:44:26.902782+00:00
-- url     : https://prove2.me/theorems/0329249e-aaf9-5520-9ec0-9845a3d75e54
-- title:
--   Tangential derivative on the unit circle of a map with boundary values in a closed subspace
-- statement:
--   Let $F$ be a real normed space and $L\subset F$ a closed linear subspace. Let $U\subset\mathbb{C}$ be open, $D$ the closed unit disk, and $z\in U\cap\partial D$. Let $u:\mathbb{C}\to F$ be differentiable within $U\cap D$ at $z$, with $u(w)\in L$ for every $w\in U\cap\partial D$. Then
--   $$Du(z)(iz)\in L,$$
--   where $Du(z)$ is the derivative of $u$ within $U\cap D$ at $z$ and $iz$ is the tangent direction of the circle at $z$.
--
--   Role: boundary values in a subspace force the tangential derivative into that subspace; used to verify boundary conditions for pseudoholomorphic disks with totally real boundary.
--
--   **Formalization Note** The derivative is `fderivWithin ℝ u (U ∩ closedBall 0 1) z (Complex.I * z)`.
-- source:
--   Elementary

import Mathlib

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Tangential derivative along the unit circle of a map with boundary values in a subspace. Let `F`
be a real normed space, `L ⊆ F` a closed linear subspace, `U ⊆ ℂ` open, and `u` differentiable
within `U ∩ D` (`D` the closed unit disk) at a point `z ∈ U ∩ ∂D`, with `u(w) ∈ L` for every
`w ∈ U ∩ ∂D`. Then the derivative of `u` within `U ∩ D` at `z` in the tangent direction `i z` lies
in `L`. -/
theorem fderivWithin_I_mul_mem_of_sphere_mem {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Submodule ℝ F) (hL : IsClosed (L : Set F)) {U : Set ℂ} (hU : IsOpen U) {u : ℂ → F}
    {z : ℂ} (hz : z ∈ U ∩ Metric.sphere (0 : ℂ) 1)
    (hd : DifferentiableWithinAt ℝ u (U ∩ closedBall 0 1) z)
    (hbd : ∀ w ∈ U ∩ Metric.sphere (0 : ℂ) 1, u w ∈ L) :
    fderivWithin ℝ u (U ∩ closedBall 0 1) z (Complex.I * z) ∈ L := by
  sorry

end FiniteEnergyPlane
