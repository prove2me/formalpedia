-- Prove2me | Theorems.hex_32.hex_08.Thm_Mata2024_Bridges_rawStrictBelowIgnoresTimeZero
-- name    : Mata2024.Bridges.rawStrictBelowIgnoresTimeZero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:39:35.80375+00:00
-- url     : https://prove2.me/theorems/320812b1-daa1-5efb-be42-705f1e976c7a
-- title:
--   RawStrictBelowIgnoresTimeZero
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.rawStrictBelowIgnoresTimeZero {Ω : Type} (X : ℝ≥0→Ω→ℝ) (ω : Ω)
    (x a : ℝ) (hx : a ≤ x+X 0 ω) :
    strictBelow (fun t w => x+X t w) a ω = firstBelow (fun t w => x+X t w) a ω := by sorry
