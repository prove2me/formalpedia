-- Prove2me | Theorems.hex_13.hex_10.Thm_Kyprianou_Ch08_StageB_nonnegativeTiltNegativeSupportContinuous
-- name    : Kyprianou.Ch08.StageB.nonnegativeTiltNegativeSupportContinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:44:46.658128+00:00
-- url     : https://prove2.me/theorems/13102ec9-aeca-5581-935b-88571a52e80c
-- title:
--   Continuity of a weighted negative-support Laplace integral at every nonnegative tilt
-- statement:
--   An integrable nonnegative weight and a nonpositive mark give a continuous tilted integral on the nonnegative half-line, including at zero.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.LeftRightNhds

open Filter Set MeasureTheory
open scoped Topology
set_option autoImplicit false

/-- A measurable nonpositive mark and an integrable nonnegative
    weight give a continuous Laplace integral on the nonnegative
    half-line, including its right endpoint zero. -/

theorem Kyprianou.Ch08.StageB.nonnegativeTiltNegativeSupportContinuous {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (Y K : Ω → ℝ) (hY : Measurable Y) (hK : Measurable K)
    (hNeg : ∀ᵐ w ∂P, Y w ≤ 0) (hPos : ∀ᵐ w ∂P, 0 ≤ K w)
    (hI : Integrable K P) :
    ContinuousOn (fun b : ℝ => ∫ w, K w * Real.exp (b*Y w) ∂P) (Ici 0) := by sorry
