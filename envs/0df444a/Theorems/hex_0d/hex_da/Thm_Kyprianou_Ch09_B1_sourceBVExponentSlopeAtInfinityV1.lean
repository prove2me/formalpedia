-- Prove2me | Theorems.hex_0d.hex_da.Thm_Kyprianou_Ch09_B1_sourceBVExponentSlopeAtInfinityV1
-- name    : Kyprianou.Ch09.B1.sourceBVExponentSlopeAtInfinityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:34:22.142948+00:00
-- url     : https://prove2.me/theorems/0dda2aae-7c8f-5e3f-8d4c-c3b2949863c8
-- title:
--   Bounded-variation source Laplace exponent has slope d at infinity
-- statement:
--   If the source Laplace exponent has its bounded-variation integral form and ψ(1)<d, then ψ(θ)/θ tends to d as θ tends to infinity.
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
by the Laplace parameter vanishes at infinity. The slope is the source
upward drift, with integrability of the unit jump kernel forced by the
strict inequality ψ(1)<d. -/

theorem Kyprianou.Ch09.B1.sourceBVExponentSlopeAtInfinityV1 (μ : Measure ℝ) (ψ : ℝ → ℝ) (d : ℝ)
    (hone : ψ 1 < d)
    (hψ : ∀ θ ≥ 0,
      ψ θ = d * θ - ∫ y in Ioi (0 : ℝ), (1 - Real.exp (-θ * y)) ∂μ) :
    Tendsto (fun θ => ψ θ / θ) atTop (𝓝 d) := by sorry
