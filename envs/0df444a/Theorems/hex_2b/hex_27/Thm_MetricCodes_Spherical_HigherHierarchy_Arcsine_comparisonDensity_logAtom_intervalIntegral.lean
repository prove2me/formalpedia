-- Prove2me | Theorems.hex_2b.hex_27.Thm_MetricCodes_Spherical_HigherHierarchy_Arcsine_comparisonDensity_logAtom_intervalIntegral
-- name    : MetricCodes.Spherical.HigherHierarchy.Arcsine.comparisonDensity_logAtom_intervalIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:30.752311+00:00
-- url     : https://prove2.me/theorems/2b275226-aacd-4afa-b1a1-1c72ce898cc7
-- title:
--   MetricCodes.Spherical.HigherHierarchy.Arcsine.comparisonDensity_logAtom_intervalIntegral
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | MetricCodes | external Lean 4.33.1 validation; bundle SHA256 71efd718b78c759bacc3930a694e994b71f3298c205f9195221b6370cac788b3

import Definitions.hex_6a.hex_34.Def_SpherePacking
import Definitions.hex_f4.hex_9b.Def_MetricCodes
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
open MetricCodes
open MetricCodes.Spherical
open MetricCodes.Spherical.HigherHierarchy
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Interval
open MetricCodes.Spherical.HigherHierarchy.Arcsine

theorem MetricCodes.Spherical.HigherHierarchy.Arcsine.comparisonDensity_logAtom_intervalIntegral
    {a : ℝ} (ha : 0 ≤ a) :
    (∫ t in (0 : ℝ)..(1 / 4 : ℝ),
      Real.log ((t + a * (1 + a)) / t) /
        Real.sqrt (1 / 4 - t)) =
      2 * ((1 + a) * Real.log (1 + a) - a * Real.log a) := by sorry
