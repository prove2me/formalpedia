-- Prove2me | Theorems.hex_1f.hex_6d.Thm_Kyprianou_Ch06_WorkerC_inverseSlopeFromSingularRemainder
-- name    : Kyprianou.Ch06.WorkerC.inverseSlopeFromSingularRemainder
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:34:53.805135+00:00
-- url     : https://prove2.me/theorems/1f6d7958-ac80-5011-860a-81b9276ed0dc
-- title:
--   Almost everywhere inverse clock slope from a singular remainder
-- statement:
--   If the increments of an inverse clock on a bounded interval decompose into a linear coefficient and the masses of a finite singular measure, its right derivative equals that coefficient at Lebesgue-almost every interior level.
-- source:
--   Kyprianou Chapter 6, Corollary 6.11

import Theorems.hex_89.hex_99.Thm_Kyprianou_Ch06_WorkerC_singularMeasureRightIntervalSlope
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- A monotone inverse with a finite singular remainder has right slope
equal to its linear occupation coefficient at almost every interior level. -/

theorem Kyprianou.Ch06.WorkerC.inverseSlopeFromSingularRemainder (R : NNReal → NNReal) (H a : NNReal)
    (mu : Measure Real) [IsFiniteMeasure mu]
    (hs : mu ⟂ₘ (volume : Measure Real))
    (hR : MonotoneOn R (Icc 0 H))
    (hMass : ∀ u v : NNReal, u ≤ v → v ≤ H →
      (mu (Ioc (u : Real) (v : Real))).toReal =
        (R v : Real)-(R u : Real)-(a : Real)*((v : Real)-(u : Real))) :
    ∀ᵐ x ∂(volume : Measure Real), 0 < x → x < (H : Real) →
      Tendsto (fun h : Real =>
        ((R (x+h).toNNReal : Real)-(R x.toNNReal : Real))/h)
        (nhdsWithin 0 (Ioi 0)) (nhds (a : Real)) := by
  sorry
