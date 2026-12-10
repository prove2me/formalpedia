-- Prove2me | Theorems.hex_0d.hex_a7.Thm_Mata2024_Bridges_upperPathRealOccupationCut
-- name    : Mata2024.Bridges.upperPathRealOccupationCut
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:32:30.210589+00:00
-- url     : https://prove2.me/theorems/0da7806b-a20e-51e6-a981-4c0c06f3a7a2
-- title:
--   UpperPathRealOccupationCut
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

open Classical in

theorem Mata2024.Bridges.upperPathRealOccupationCut (α : ℝ) (s : ℝ≥0) (u : ℝ≥0∞)
    (F G H : ℝ≥0 → ℝ) (hBefore : ∀ t < s, F t=G t)
    (hAfter : ∀ t, F (s+t)=H t)
    (hI₁ : IntegrableOn (fun t : ℝ => if (t.toNNReal : ℝ≥0∞) <
      (s : ℝ≥0∞)+u then Real.exp (-α*t)*F t.toNNReal else 0)
      (Ici (0:ℝ)))
    (hI₂ : IntegrableOn (fun t : ℝ => if (t.toNNReal : ℝ≥0∞) < u
      then Real.exp (-α*t)*H t.toNNReal else 0) (Ici (0:ℝ))) :
    (∫ t in Ici (0:ℝ), if (t.toNNReal : ℝ≥0∞) <
        (s : ℝ≥0∞)+u then Real.exp (-α*t)*F t.toNNReal else 0 ∂volume) =
    (∫ t in Ici (0:ℝ), if (t.toNNReal : ℝ≥0∞) < (s:ℝ≥0∞)
        then Real.exp (-α*t)*G t.toNNReal else 0 ∂volume) +
      Real.exp (-α*(s:ℝ))*(∫ t in Ici (0:ℝ), if (t.toNNReal : ℝ≥0∞) < u
        then Real.exp (-α*t)*H t.toNNReal else 0 ∂volume) := by sorry
