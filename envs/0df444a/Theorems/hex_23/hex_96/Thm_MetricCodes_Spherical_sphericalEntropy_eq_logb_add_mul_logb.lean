-- Prove2me | Theorems.hex_23.hex_96.Thm_MetricCodes_Spherical_sphericalEntropy_eq_logb_add_mul_logb
-- name    : MetricCodes.Spherical.sphericalEntropy_eq_logb_add_mul_logb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:30.752311+00:00
-- url     : https://prove2.me/theorems/23964dd7-269e-43ef-ab0f-e8bd9c0f991d
-- title:
--   MetricCodes.Spherical.sphericalEntropy_eq_logb_add_mul_logb
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | MetricCodes | external Lean 4.33.1 validation; bundle SHA256 71efd718b78c759bacc3930a694e994b71f3298c205f9195221b6370cac788b3

import Definitions.hex_6a.hex_34.Def_SpherePacking
import Definitions.hex_f4.hex_9b.Def_MetricCodes
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
open MetricCodes
open MetricCodes.Spherical
noncomputable section
open Filter Topology
open scoped Topology

theorem MetricCodes.Spherical.sphericalEntropy_eq_logb_add_mul_logb
    {a : ℝ} (ha : 0 < a) :
    MetricCodes.sphericalEntropy a =
      Real.logb 2 (1 + a) + a * Real.logb 2 ((1 + a) / a) := by sorry
