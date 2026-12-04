-- Prove2me | Theorems.hex_2d.hex_89.Thm_FiniteEnergyPlane_fderivWithin_one_mem_of_eventually_real
-- name    : FiniteEnergyPlane.fderivWithin_one_mem_of_eventually_real
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T11:58:33.798382+00:00
-- url     : https://prove2.me/theorems/2d891590-7e85-55de-9f04-cbfd6bc85de5
-- title:
--   The real-direction derivative of a map with values in a closed subspace along the real axis lies in that subspace
-- statement:
--   Let $E$ be a real normed space, $L\subset E$ a closed linear subspace, $u:\mathbb C\to E$, $S\subset\mathbb C$ and $x\in\mathbb R$. Suppose $u$ is differentiable within $S$ at $x$, and that for all real $t$ in a neighbourhood of $x$ we have $t\in S$ and $u(t)\in L$. Then the derivative of $u$ within $S$ at $x$ maps $1$ into $L$:
--   $$D_Su(x)\,1\in L .$$
--
--   Role: on a domain whose boundary contains a segment of the real axis, a boundary condition $u(\mathbb R)\subset L$ forces the tangential derivative $\partial_x u$ to lie in $L$ there, whichever one-sided derivative within the domain is used.
--
--   **Formalization Note** The derivative is `fderivWithin ℝ u S x`; no unique-differentiability hypothesis on $S$ is assumed.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, proof of Theorem 32 (auxiliary statement)

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic

namespace FiniteEnergyPlane

open Filter Topology

/-- Real-direction derivative of a map that takes values in a closed subspace along the real axis.
Let `u : ℂ → E`, `S ⊆ ℂ`, `x ∈ ℝ`, and `L` a closed subspace of `E`. If `u` is differentiable
within `S` at `x` and, for all real `t` near `x`, `t ∈ S` and `u t ∈ L`, then the derivative of `u`
within `S` at `x` maps `1` into `L`. -/
theorem fderivWithin_one_mem_of_eventually_real {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : Submodule ℝ E) (hLc : IsClosed (L : Set E)) (u : ℂ → E) (S : Set ℂ)
    (x : ℝ) (hd : DifferentiableWithinAt ℝ u S (x : ℂ))
    (hS : ∀ᶠ t : ℝ in 𝓝 x, (t : ℂ) ∈ S ∧ u (t : ℂ) ∈ L) :
    fderivWithin ℝ u S (x : ℂ) 1 ∈ L := by
  sorry

end FiniteEnergyPlane
