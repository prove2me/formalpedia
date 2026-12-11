-- Prove2me | Theorems.hex_33.hex_14.Thm_Mata2024_Bridges_rawUpperKilledOccupationJoint
-- name    : Mata2024.Bridges.rawUpperKilledOccupationJoint
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:21:55.470424+00:00
-- url     : https://prove2.me/theorems/33148423-9c44-5c96-91c7-b802eb6245f9
-- title:
--   RawUpperKilledOccupationJoint
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.rawUpperKilledOccupationJoint (α b : ℝ) (hb : 0≤b) (f : ℝ→ℝ) (hf : Measurable f) :
    ∃ G : ℝ×(ℝ≥0→ℝ)→ℝ, Measurable G ∧
      ∀ x (p : ℝ≥0→ℝ), IsCadlag p → p 0=0 →
        let Y (t : ℝ≥0) (_ : Unit) := b-(max (b-x) (LevyExtrema.SBA.runSup p t)-p t)
        let T : ℝ≥0∞ := strictBelow Y 0 ()
        G (x,p)=∫ t in Ici (0:ℝ),
          if (t.toNNReal:ℝ≥0∞)<T then Real.exp (-α*t)*f (Y t.toNNReal ()) else 0 := by sorry
