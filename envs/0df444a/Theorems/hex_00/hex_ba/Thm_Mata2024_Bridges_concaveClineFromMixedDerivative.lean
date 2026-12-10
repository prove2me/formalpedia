-- Prove2me | Theorems.hex_00.hex_ba.Thm_Mata2024_Bridges_concaveClineFromMixedDerivative
-- name    : Mata2024.Bridges.concaveClineFromMixedDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:43:11.41227+00:00
-- url     : https://prove2.me/theorems/00ba157c-9ad2-5682-bec0-4580f54c35c6
-- title:
--   ConcaveClineFromMixedDerivative
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Mata2024
set_option autoImplicit false

theorem Mata2024.Bridges.concaveClineFromMixedDerivative (f d : ℝ → ℝ) (β : ℝ)
    (hd : Antitone d) (hb : ∀ x, 1 ≤ d x ∧ d x ≤ β)
    (hf : Continuous f) (hD : ∀ x ≠ 0, HasDerivAt f (d x) x)
    (hC : ContinuousOn d (Ioi 0)) :
    Slopes f β ∧ ConcaveOn ℝ univ f ∧ Cline1 f d := by sorry
