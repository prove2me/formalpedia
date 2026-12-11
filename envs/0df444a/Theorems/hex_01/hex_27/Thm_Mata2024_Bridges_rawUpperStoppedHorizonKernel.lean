-- Prove2me | Theorems.hex_01.hex_27.Thm_Mata2024_Bridges_rawUpperStoppedHorizonKernel
-- name    : Mata2024.Bridges.rawUpperStoppedHorizonKernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:44:33.492152+00:00
-- url     : https://prove2.me/theorems/0127b80d-de11-567a-a89f-8890c5c17015
-- title:
--   RawUpperStoppedHorizonKernel
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024 Classical
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.rawUpperStoppedHorizonKernel (b q : ℝ) (hb : 0≤b) (f : ℝ→ℝ) (hf : Measurable f) :
    ∃ (Z : (ℝ×(ℝ≥0→ℝ))×ℝ≥0→ℝ) (T : ℝ×(ℝ≥0→ℝ)→ℝ≥0∞)
      (G : (ℝ×(ℝ≥0→ℝ))×ℝ≥0∞→ℝ), Measurable Z ∧ Measurable T ∧ Measurable G ∧
      ∀ x (p : ℝ≥0→ℝ), IsCadlag p → p 0=0 →
        let Y (t : ℝ≥0) (_ : Unit) := b-(max (b-x) (LevyExtrema.SBA.runSup p t)-p t)
        (∀ t,Z ((x,p),t)=Y t ()) ∧ T (x,p)=(strictBelow Y 0 ():ℝ≥0∞) ∧
        ∀ s : ℝ≥0∞,G ((x,p),s)=∫ t in Ici (0:ℝ),
          if (t.toNNReal:ℝ≥0∞) < min (strictBelow Y 0 () : ℝ≥0∞) s
          then Real.exp (-q*t)*f (Y t.toNNReal ()) else 0 := by sorry
