-- Prove2me | Theorems.hex_0d.hex_5d.Thm_MetricCodes_Spherical_HigherHierarchyChebyshev_angularAmplitude_sqrt_complement
-- name    : MetricCodes.Spherical.HigherHierarchyChebyshev.angularAmplitude_sqrt_complement
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:34.786068+00:00
-- url     : https://prove2.me/theorems/0d5df0c5-b180-4187-af9c-3300650118cc
-- title:
--   MetricCodes.Spherical.HigherHierarchyChebyshev.angularAmplitude_sqrt_complement
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | MetricCodes | external Lean 4.33.1 validation; bundle SHA256 71efd718b78c759bacc3930a694e994b71f3298c205f9195221b6370cac788b3

import Definitions.hex_6a.hex_34.Def_SpherePacking
import Definitions.hex_f4.hex_9b.Def_MetricCodes
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped Interval
open MetricCodes MetricCodes.Spherical MetricCodes.Spherical.HigherHierarchyChebyshev

theorem MetricCodes.Spherical.HigherHierarchyChebyshev.angularAmplitude_sqrt_complement {R : ℝ} (hR : 0 < R)
    (t : ℝ) :
    Real.sqrt
        (1 - (angularAmplitude R * Real.sin (Real.pi * t / 2)) ^ 2) =
      Real.sqrt (1 + 4 * R * Real.cos (Real.pi * t / 2) ^ 2) /
        Real.sqrt (1 + 4 * R) := by sorry
