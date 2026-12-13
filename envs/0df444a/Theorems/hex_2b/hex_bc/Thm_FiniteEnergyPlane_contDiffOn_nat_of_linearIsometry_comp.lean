-- Prove2me | Theorems.hex_2b.hex_bc.Thm_FiniteEnergyPlane_contDiffOn_nat_of_linearIsometry_comp
-- name    : FiniteEnergyPlane.contDiffOn_nat_of_linearIsometry_comp
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-13T21:18:07.661862+00:00
-- url     : https://prove2.me/theorems/2bbc5e9e-73a5-5a55-9513-8c06374c8476
-- title:
--   Finite-order smoothness through a linear isometry from a complete space
-- statement:
--   Let $X$, $S$, $E$ be real normed spaces with $S$ complete, let $\iota:S\to E$ be a linear isometry, let $U\subseteq X$ be open and $G:X\to S$. Let $n\in\mathbb{N}$. If $\iota\circ G$ is of class $C^n$ on $U$, then $G$ is of class $C^n$ on $U$.
--
--   In particular, a map into a closed subspace of a Banach space is $C^n$ as soon as it is $C^n$ as a map into the ambient space.
--
--   Role: finite-order companion of `FiniteEnergyPlane.contDiffOn_of_linearIsometry_comp` (the $C^\infty$ case); used to restrict the codomain of nonlinear Cauchy–Riemann operators to closed Sobolev subspaces of jet spaces.
--
--   **Formalization Note** $C^n$ on $U$ is `ContDiffOn ℝ n` with `n : ℕ` cast to the smoothness order; the isometry is `ι : S →ₗᵢ[ℝ] E`; all three spaces live in one universe.
-- source:
--   Standard (codomain restriction of $C^n$ maps); finite-order version of FiniteEnergyPlane.contDiffOn_of_linearIsometry_comp

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry

namespace FiniteEnergyPlane

open scoped ContDiff

universe u

/-- Finite-order smoothness through a linear isometry: if `ι : S →ₗᵢ[ℝ] E` is a linear isometry
from a complete space and `ι ∘ G` is `C^n` (`n : ℕ`) on an open set `U`, then `G` is `C^n` on `U`.
In particular a map into a closed subspace is `C^n` as soon as it is `C^n` into the ambient
space. -/
theorem contDiffOn_nat_of_linearIsometry_comp (n : ℕ) {X S E : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ι : S →ₗᵢ[ℝ] E) {G : X → S} {U : Set X}
    (hU : IsOpen U) (h : ContDiffOn ℝ n (ι ∘ G) U) : ContDiffOn ℝ n G U := by
  sorry

end FiniteEnergyPlane
