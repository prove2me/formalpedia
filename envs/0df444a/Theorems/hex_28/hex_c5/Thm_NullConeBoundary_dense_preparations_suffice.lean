-- Prove2me | Theorems.hex_28.hex_c5.Thm_NullConeBoundary_dense_preparations_suffice
-- name    : NullConeBoundary.dense_preparations_suffice
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T08:33:52.930844+00:00
-- url     : https://prove2.me/theorems/28c5b03f-0534-452e-9156-650ac65fcf23
-- title:
--   Extend a common mixed-amplitude comparison from a dense set
-- statement:
--   Let $H$ be a complex inner-product space, $K$ a complex normed space, and $C\colon H\to K$ a continuous linear map. Let $(Y,\pi)$ be a probability space with a field $v\colon Y\to H$ of norm at most one almost everywhere, such that the squared overlap $|\langle x,v(y)\rangle|^2$ is integrable for each $x$. Fix real $B$ and $\varepsilon$. If
--
--   $$
--   \|Cx\|^2\leq B\int |\langle x,v(y)\rangle|^2\,d\pi(y)+\varepsilon\|x\|^2
--   $$
--
--   holds on a dense subset of $H$, then it holds for all $x\in H$. This extends a single comparison on dense open preparations to every test vector in the boundary comparison.
-- source:
--   Original Prove2Me boundary-saddle result motivated by Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, Appendix D.3, Eqs. (D.48)–(D.49), https://arxiv.org/html/2611.34924v1#A4.E48.

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set
open scoped Topology

theorem NullConeBoundary.dense_preparations_suffice {Y H : Type*} [MeasurableSpace Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H] {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    (π : Measure Y) [IsProbabilityMeasure π] (v : Y → H)
    (unit : ∀ᵐ y ∂π, ‖v y‖ ≤ 1) (intQ : ∀ x : H, Integrable (fun y => ‖inner ℂ x (v y)‖^2) π)
    (C : H →L[ℂ] K) (B ε : ℝ) {D : Set H} (dense : Dense D)
    (mixed : ∀ x ∈ D, ‖C x‖^2 ≤ B*(∫ y, ‖inner ℂ x (v y)‖^2 ∂π)+ε*‖x‖^2) :
    ∀ x : H, ‖C x‖^2 ≤ B*(∫ y, ‖inner ℂ x (v y)‖^2 ∂π)+ε*‖x‖^2 := by sorry
