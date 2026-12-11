-- Prove2me | Theorems.hex_20.hex_dd.Thm_FiniteEnergyPlane_exists_eq_of_locallyInjective_circleLoop
-- name    : FiniteEnergyPlane.exists_eq_of_locallyInjective_circleLoop
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-10T20:27:53.005861+00:00
-- url     : https://prove2.me/theorems/20dddeb2-9446-5ba2-8ccd-fdb884b54195
-- title:
--   A locally injective loop on the unit circle is onto
-- statement:
--   Let $\gamma:\mathbb{R}\to\mathbb{C}$ be continuous and $1$-periodic with $|\gamma(t)|=1$ for all $t$, and locally injective: every $t$ has a neighbourhood on which $\gamma$ is injective. Then every point $y$ of the unit circle is a value of $\gamma$.
--
--   Role: a basic fact used to show that boundary loops transverse to a foliation of a disk by arcs meet every leaf.
--
--   **Formalization Note** Local injectivity is `∀ t, ∃ ε > 0, InjOn γ (ball t ε)`.
-- source:
--   Elementary topology of the circle

import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Defs

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- A continuous `1`-periodic loop on the unit circle that is locally injective passes through every
point of the unit circle. -/
theorem exists_eq_of_locallyInjective_circleLoop (γ : ℝ → ℂ) (hγ : Continuous γ)
    (hp : Function.Periodic γ 1) (h1 : ∀ t, ‖γ t‖ = 1)
    (hloc : ∀ t, ∃ ε > 0, InjOn γ (ball t ε)) (y : ℂ) (hy : ‖y‖ = 1) : ∃ t, γ t = y := by
  sorry

end FiniteEnergyPlane
