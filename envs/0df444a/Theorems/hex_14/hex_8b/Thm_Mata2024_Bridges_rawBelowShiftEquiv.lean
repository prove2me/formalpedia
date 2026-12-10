-- Prove2me | Theorems.hex_14.hex_8b.Thm_Mata2024_Bridges_rawBelowShiftEquiv
-- name    : Mata2024.Bridges.rawBelowShiftEquiv
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:40:14.146867+00:00
-- url     : https://prove2.me/theorems/148b9415-537e-5b16-a070-b408f008c342
-- title:
--   RawBelowShiftEquiv
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.rawBelowShiftEquiv {Ω : Type} (X : ℝ≥0→Ω→ℝ) (ω : Ω) (x a : ℝ) :
    strictBelow (fun t w => x + X t w) a ω = strictBelow X (a-x) ω ∧
    weakBelow (fun t w => x + X t w) a ω = weakBelow X (a-x) ω := by sorry
