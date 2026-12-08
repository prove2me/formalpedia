-- Prove2me | solution 3 for DensityExtension.ceilApprox_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:07:37.26401+00:00
-- url     : https://prove2.me/submissions/e601dac1-5246-4b08-9458-4f544778e2a1

import Init
import Mathlib.Topology.MetricSpace.Basic
import Definitions.hex_ea.hex_a2.Def_LeanLevy_Levy_CharacteristicExponent
open scoped NNReal
theorem solution (t : ℝ≥0) (m : ℕ) :
    (DensityExtension.ceilApprox t m : ℝ) = ↑⌈(t : ℝ) * ↑(m + 1)⌉₊ / ↑(m + 1) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
