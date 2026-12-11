-- Prove2me | Theorems.hex_48.hex_a7.Thm_Mata2024_Bridges_coreRewardRegularityInterior
-- name    : Mata2024.Bridges.coreRewardRegularityInterior
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:32:10.263883+00:00
-- url     : https://prove2.me/theorems/48a71886-73dd-5b46-abf7-88ced34f2e66
-- title:
--   CoreRewardRegularityInterior
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024 AvramDividend.Classical Classical
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem Mata2024.Bridges.coreRewardRegularityInterior {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0→Ω→ℝ) (hX : ∀ t,Measurable (X t))
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)))
    (L : SpectrallyNegativeLevy P.completion F) (hRisk : Noba2018.Periodic.RiskModel L)
    (hL : ∀ᵐ ω ∂P.completion, ∀ t,L.X t ω=X t ω) (hVar : ¬L.BoundedVariation)
    (b q C : ℝ) (hb : 0 < b) (hq : 0 < q) (hC : 0 ≤ C)
    (f : ℝ→ℝ) (hf : Measurable f) (hB : ∀ y, ‖f y‖≤C) (dual : Bool)
    (G : ℝ×(ℝ≥0→ℝ)→ℝ) (hmG : Measurable G)
    (hG : ∀ x (p : ℝ≥0→ℝ), IsCadlag p → p 0=0 →
        let Y (t : ℝ≥0) (_ : Unit) := b-(max (b-x) (LevyExtrema.SBA.runSup p t)-p t)
        let T : ℝ≥0∞ := strictBelow Y 0 ()
        G (x,p)=∫ t in Ici (0:ℝ),
          if (t.toNNReal:ℝ≥0∞) < T then Real.exp (-q*t)*f (Y t.toNNReal ()) else 0) :
    ∃ (g d : ℝ→ℝ), DensityOn g d (Ioc 0 b) ∧ ContinuousOn d (Ioc 0 b) ∧
      ContinuousWithinAt g (Iio b) b ∧
      ∀ x∈Ioo 0 b,g x=∫ ω,G (x,fun t => if dual then -X t ω else X t ω) ∂P := by sorry
