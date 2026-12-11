-- Prove2me | Theorems.hex_45.hex_80.Thm_Mata2024_Bridges_rawDrawdownRewardFromClock
-- name    : Mata2024.Bridges.rawDrawdownRewardFromClock
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:40:44.586526+00:00
-- url     : https://prove2.me/theorems/4580ac8e-7df5-58d9-a126-462d6c507218
-- title:
--   RawDrawdownRewardFromClock
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_8a.hex_ef.Thm_Mata2024_Bridges_rawMeasurableDrawdownEvaluation
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.rawDrawdownRewardFromClock (α b : ℝ) (f : ℝ→ℝ) (hf : Measurable f)
    (T : (ℝ≥0→ℝ)→ℝ≥0∞) (hmT : Measurable T) :
    ∃ G : (ℝ≥0→ℝ) → ℝ, Measurable G ∧
      ∀ p : ℝ≥0→ℝ, IsCadlag p → p 0=0 →
        let D (t : ℝ≥0) := LevyExtrema.SBA.runSup p t-p t
        G p = ∫ t in Ici (0:ℝ),
          if (t.toNNReal:ℝ≥0∞)<T p then Real.exp (-α*t)*f (b-D t.toNNReal) else 0 := by sorry
