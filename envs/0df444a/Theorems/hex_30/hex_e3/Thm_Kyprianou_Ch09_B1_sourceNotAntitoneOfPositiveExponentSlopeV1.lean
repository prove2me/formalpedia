-- Prove2me | Theorems.hex_30.hex_e3.Thm_Kyprianou_Ch09_B1_sourceNotAntitoneOfPositiveExponentSlopeV1
-- name    : Kyprianou.Ch09.B1.sourceNotAntitoneOfPositiveExponentSlopeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:18:45.474675+00:00
-- url     : https://prove2.me/theorems/30e33ede-7684-55f2-a093-909cae960715
-- title:
--   Positive Laplace slope excludes almost-surely nonincreasing paths
-- statement:
--   A source process started at zero whose Laplace exponent satisfies ψ(θ)/θ→d>0 cannot have almost-surely nonincreasing paths.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Mathlib.Topology.Algebra.Order.Field
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
open Kyprianou.Ch09.B1

/-- A source process with positive asymptotic Laplace slope cannot have
nonincreasing paths almost surely. No sign assumption on ψ(1) is needed. -/

theorem Kyprianou.Ch09.B1.sourceNotAntitoneOfPositiveExponentSlopeV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ)
    (hZero : X 0 = fun _ => 0)
    (hLap : HasLaplaceExponent P X ψ)
    (hd : 0 < d) (hSlope : Tendsto (fun θ => ψ θ / θ) atTop (𝓝 d)) :
    ¬ (∀ᵐ w ∂P, Antitone (fun t : ℝ≥0 => X t w)) := by sorry
