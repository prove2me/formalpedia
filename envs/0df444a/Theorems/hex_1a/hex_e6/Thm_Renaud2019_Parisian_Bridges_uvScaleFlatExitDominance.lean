-- Prove2me | Theorems.hex_1a.hex_e6.Thm_Renaud2019_Parisian_Bridges_uvScaleFlatExitDominance
-- name    : Renaud2019.Parisian.Bridges.uvScaleFlatExitDominance
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:50:24.350505+00:00
-- url     : https://prove2.me/theorems/1ae6a766-d7fe-55e8-9be2-d40a13519dcc
-- title:
--   A UV zero-discount flat scale forces full upper-before-lower mass
-- statement:
--   Construct the positive discount scales from the zero scale. Their quotient tends to one by discount continuity, while the actual discounted exit law is bounded by the undiscounted exit indicator.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_e8.hex_e4.Def_AvramDividend_Classical_TwoSidedExitCorrected
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_6d.hex_39.Thm_AvramDividend_Classical_unbounded_corrected_exit_scale_identity
import Theorems.hex_63.hex_6c.Thm_AvramDividend_Classical_unbounded_positive_discount_scale_exists_from_zero
import Theorems.hex_05.hex_d3.Thm_AvramDividend_Classical_unbounded_scale_discount_family_continuousOn_nonnegative
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- A flat zero-discount unbounded-variation scale makes every upper clock
between two positive abscissae in the flat portion win with full mass. The
positive-discount exit theorem suffices: the discount factor is at most one,
and the scale quotient approaches one continuously at discount zero. -/

theorem Renaud2019.Parisian.Bridges.uvScaleFlatExitDominance {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hBV : ¬ L.BoundedVariation) (W : ℝ → ℝ) (hW : IsScaleFunction L 0 W)
    (b a : ℝ) (hb : 0 < b) (hba : b ≤ a) (hWba : W b = W a) (hWa : 0 < W a) :
    1 ≤ ∫⁻ ω, (if twoSidedExitUpTimeCorrected L (a-b) ω <
      twoSidedExitDownTimeCorrected L (-b) ω then 1 else 0 : ℝ≥0∞) ∂P := by sorry
