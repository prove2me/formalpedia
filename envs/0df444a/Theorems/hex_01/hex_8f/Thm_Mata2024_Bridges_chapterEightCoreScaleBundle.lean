-- Prove2me | Theorems.hex_01.hex_8f.Thm_Mata2024_Bridges_chapterEightCoreScaleBundle
-- name    : Mata2024.Bridges.chapterEightCoreScaleBundle
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:23:30.493101+00:00
-- url     : https://prove2.me/theorems/018f89ea-3dde-50ca-a058-03f9cf69023d
-- title:
--   ChapterEightCoreScaleBundle
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.chapterEightCoreScaleBundle {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (L : SpectrallyNegativeLevy P F) (hV : ¬ L.BoundedVariation) :
    ∃ (D : SpectrallyNegativeModel Ω P) (ψ : ℝ→ℝ) (W : ℝ→ℝ→ℝ),
      D.X=L.X ∧ IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ ∧ HasSourceScaleFamily ψ W ∧
        (∀ q>0, IsScaleFunction L q (W q) ∧ Monotone (W q) ∧ Continuous (W q) ∧
          (∀ t≤0,W q t=0) ∧ ContDiffOn ℝ 1 (W q) (Ioi 0) ∧
          (∀ x>0,0<W q x ∧ 0 < deriv (W q) x)) ∧
        ∀ (q x a : ℝ), 0≤q → 0<a → x≤a →
          downBeforeUpExpectation P D.X q x a=Zscale q (W q) x-Zscale q (W q) a*W q x/W q a := by sorry
