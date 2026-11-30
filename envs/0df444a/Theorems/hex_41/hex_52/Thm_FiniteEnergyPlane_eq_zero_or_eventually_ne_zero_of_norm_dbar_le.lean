-- Prove2me | Theorems.hex_41.hex_52.Thm_FiniteEnergyPlane_eq_zero_or_eventually_ne_zero_of_norm_dbar_le
-- name    : FiniteEnergyPlane.eq_zero_or_eventually_ne_zero_of_norm_dbar_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-28T10:22:10.144198+00:00
-- url     : https://prove2.me/theorems/41520ca1-fc72-5446-9db2-b137301bc17c
-- title:
--   A smooth function satisfying a Cauchy-Riemann inequality on a connected open set vanishes identically or has isolated zeros
-- statement:
--   Let $U\subseteq\mathbb{C}$ be open and connected, and let $g:\mathbb{C}\to\mathbb{C}$ be $C^\infty$ on $U$ with
--   $$|\partial_s g(z)+i\,\partial_t g(z)|\le M\,|g(z)|\qquad (z\in U)$$
--   for a constant $M$. Then either $g\equiv 0$ on $U$, or every point $z\in U$ has a punctured neighbourhood on which $g$ has no zeros.
--
--   This is the global form of unique continuation for the Cauchy–Riemann inequality: it is used to show that a nontrivial solution of a linear Cauchy–Riemann type equation has only isolated zeros, so that zero counts by winding numbers apply.
--
--   **Formalization Note** $\partial_s g(z)=Dg(z)\,1$ and $\partial_t g(z)=Dg(z)\,i$ (`fderiv ℝ g z 1`, `fderiv ℝ g z Complex.I`). "Isolated" is `∀ᶠ y in 𝓝[≠] z, g y ≠ 0`, stated at every point of $U$ (at non-zeros it is just continuity).
-- source:
--   Standard; see D. McDuff, D. Salamon, J-holomorphic Curves and Symplectic Topology, Section 2.3

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- On a preconnected open set, a smooth `g` with `|∂ₛg + i ∂ₜg| ≤ M |g|` either vanishes
identically or has only isolated zeros. -/
theorem eq_zero_or_eventually_ne_zero_of_norm_dbar_le (g : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hUc : IsPreconnected U) (hg : ContDiffOn ℝ ∞ g U) (M : ℝ)
    (hM : ∀ z ∈ U, ‖fderiv ℝ g z 1 + Complex.I * fderiv ℝ g z Complex.I‖ ≤ M * ‖g z‖) :
    (∀ z ∈ U, g z = 0) ∨ ∀ z ∈ U, ∀ᶠ y in 𝓝[≠] z, g y ≠ 0 := by
  sorry

end FiniteEnergyPlane
