-- Prove2me | solution 2 for DensityExtension.ceilApprox_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:58:51.921745+00:00
-- url     : https://prove2.me/submissions/ded19cdf-31bb-4cf8-afc7-940b030a67e4

import Init
import Mathlib.Topology.MetricSpace.Basic
import Definitions.hex_ea.hex_a2.Def_LeanLevy_Levy_CharacteristicExponent
open scoped NNReal
theorem solution (t : ℝ≥0) (m : ℕ) :
    (DensityExtension.ceilApprox t m : ℝ) = ↑⌈(t : ℝ) * ↑(m + 1)⌉₊ / ↑(m + 1) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
