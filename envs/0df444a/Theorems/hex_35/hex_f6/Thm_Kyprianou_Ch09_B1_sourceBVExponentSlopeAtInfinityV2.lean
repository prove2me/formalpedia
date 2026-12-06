-- Prove2me | Theorems.hex_35.hex_f6.Thm_Kyprianou_Ch09_B1_sourceBVExponentSlopeAtInfinityV2
-- name    : Kyprianou.Ch09.B1.sourceBVExponentSlopeAtInfinityV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:44:35.483407+00:00
-- url     : https://prove2.me/theorems/35f60166-62a3-5c3c-a6d4-8f6c85438249
-- title:
--   Source BV exponent has upward drift as its asymptotic slope
-- statement:
--   For any source bounded-variation Laplace exponent with its stated positive-jump integral representation, ψ(θ)/θ tends to d as θ tends to infinity.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
set_option autoImplicit false
open MeasureTheory Filter Set Topology
open scoped Topology

/-- For a bounded-variation Laplace exponent, the pure-jump term divided
by the Laplace parameter vanishes at infinity. The slope is the source upward drift. If the formal jump integral is undefined,
its real Bochner value is zero for all sufficiently large parameters. -/

theorem Kyprianou.Ch09.B1.sourceBVExponentSlopeAtInfinityV2 (μ : Measure ℝ) (ψ : ℝ → ℝ) (d : ℝ)
    (hψ : ∀ θ ≥ 0,
      ψ θ = d * θ - ∫ y in Ioi (0 : ℝ), (1 - Real.exp (-θ * y)) ∂μ) :
    Tendsto (fun θ => ψ θ / θ) atTop (𝓝 d) := by sorry
