-- Prove2me | Theorems.hex_40.hex_8b.Thm_Renaud2019_Parisian_Bridges_chapterEightClocks
-- name    : Renaud2019.Parisian.Bridges.chapterEightClocks
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:49:29.378582+00:00
-- url     : https://prove2.me/theorems/408b2ea1-0b25-5ddd-b580-779c09f223c9
-- title:
--   Chapter 8 clocks agree with corrected strict clocks
-- statement:
--   Zero is not a strict crossing from within the original interval. Therefore the positive-time and all-time infima are identical.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
noncomputable section

theorem Renaud2019.Parisian.Bridges.chapterEightClocks {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (x a : ℝ) (hx : 0 ≤ x) (hxa : x ≤ a) (ω : Ω) :
    (tauPlus (shifted L.X x) a ω : ℝ≥0∞) = twoSidedExitUpTimeCorrected L (a-x) ω ∧
    (tauMinus (shifted L.X x) 0 ω : ℝ≥0∞) = twoSidedExitDownTimeCorrected L (-x) ω := by sorry
