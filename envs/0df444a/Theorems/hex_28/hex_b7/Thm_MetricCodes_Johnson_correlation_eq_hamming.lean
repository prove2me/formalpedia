-- Prove2me | Theorems.hex_28.hex_b7.Thm_MetricCodes_Johnson_correlation_eq_hamming
-- name    : MetricCodes.Johnson.correlation_eq_hamming
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:23.310643+00:00
-- url     : https://prove2.me/theorems/28b77f16-0b52-4ac0-87e1-85e87e3e84aa
-- title:
--   MetricCodes.Johnson.correlation_eq_hamming
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | MetricCodes | external Lean 4.33.1 validation; bundle SHA256 71efd718b78c759bacc3930a694e994b71f3298c205f9195221b6370cac788b3

import Definitions.hex_6a.hex_34.Def_SpherePacking
import Definitions.hex_f4.hex_9b.Def_MetricCodes
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
open MetricCodes
open MetricCodes.Johnson
noncomputable section
open scoped BigOperators InnerProductSpace Matrix

theorem MetricCodes.Johnson.correlation_eq_hamming {n w : ℕ}
    (hw : 0 < w) (hwn : w < n) (x y : JohnsonSphere n w) :
    correlation x y =
      1 - (n : ℝ) *
        (MetricCodes.hammingDist (x : BinaryWord n) (y : BinaryWord n) : ℝ) /
          (2 * (w : ℝ) * ((n - w : ℕ) : ℝ)) := by sorry
