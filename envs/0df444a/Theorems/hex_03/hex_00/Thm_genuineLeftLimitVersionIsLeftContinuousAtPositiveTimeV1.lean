-- Prove2me | Theorems.hex_03.hex_00.Thm_genuineLeftLimitVersionIsLeftContinuousAtPositiveTimeV1
-- name    : genuineLeftLimitVersionIsLeftContinuousAtPositiveTimeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:21:28.329968+00:00
-- url     : https://prove2.me/theorems/0300763b-2675-561f-a390-d0aab7117af5
-- title:
--   A genuine left-limit version is left-continuous at positive times
-- statement:
--   If a real-valued path has the given genuine left limit at every positive time, then the path of those left limits is itself left-continuous at every positive time. No right-continuity of the original path is needed.
-- source:
--   Kyprianou (2006), Theorem 7.7

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

theorem genuineLeftLimitVersionIsLeftContinuousAtPositiveTimeV1
    (f ell : NNReal → ℝ)
    (hLeft : ∀ t : NNReal, 0 < t → Tendsto f (nhdsWithin t (Iio t)) (nhds (ell t)))
    (t : NNReal) (ht : 0 < t) :
    Tendsto ell (nhdsWithin t (Iio t)) (nhds (ell t)) := by sorry
