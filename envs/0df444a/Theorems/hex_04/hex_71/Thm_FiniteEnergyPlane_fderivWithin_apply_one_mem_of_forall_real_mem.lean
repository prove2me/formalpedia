-- Prove2me | Theorems.hex_04.hex_71.Thm_FiniteEnergyPlane_fderivWithin_apply_one_mem_of_forall_real_mem
-- name    : FiniteEnergyPlane.fderivWithin_apply_one_mem_of_forall_real_mem
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T11:28:08.304151+00:00
-- url     : https://prove2.me/theorems/0471f276-95ca-5013-b3f3-50e3077723cb
-- title:
--   Tangential derivatives at the real axis of maps with values in a subspace on the axis
-- statement:
--   Let $E$ be a finite-dimensional real vector space and $L\subseteq E$ a linear subspace. Let $x,r\in\mathbb R$ with $r>0$, let $s\subseteq\mathbb C$ contain $B(x,r)\cap\{\operatorname{Im}z\ge0\}$, and let $u:\mathbb C\to E$ be differentiable within $s$ at $x$ with $u(t)\in L$ for every real $t$ with $|t-x|<r$. Then
--   $$D_su(x)\,1\in L,$$
--   where $D_su(x)$ is the derivative of $u$ within $s$ at $x$.
--
--   Role: boundary values of tangential derivatives of half-disk maps with boundary on a linear subspace (a totally real boundary condition) stay in that subspace; this is what lets cut-off tangential derivatives satisfy the same boundary condition.
--
--   **Formalization Note** $D_su(x)$ is `fderivWithin ℝ u s x`, and the claim is `fderivWithin ℝ u s x 1 ∈ L`.
-- source:
--   Standard

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- Tangential derivatives at the real axis stay in the boundary subspace. Let `L` be a subspace of
a finite-dimensional real vector space `E`, `x, r` real with `r > 0`, `s ⊆ ℂ` a set containing
`B(x, r) ∩ {Im z ≥ 0}`, and `u` differentiable within `s` at `x` with `u(t) ∈ L` for every real
`t ∈ B(x, r)`. Then the derivative of `u` within `s` at `x`, applied to `1`, lies in `L`. -/
theorem fderivWithin_apply_one_mem_of_forall_real_mem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℝ E) (s : Set ℂ) (u : ℂ → E)
    (x r : ℝ) (hr : 0 < r) (hs : ball (x : ℂ) r ∩ {z : ℂ | 0 ≤ z.im} ⊆ s)
    (hd : DifferentiableWithinAt ℝ u s x)
    (hL : ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) r → u t ∈ L) :
    fderivWithin ℝ u s x 1 ∈ L := by
  sorry

end FiniteEnergyPlane
