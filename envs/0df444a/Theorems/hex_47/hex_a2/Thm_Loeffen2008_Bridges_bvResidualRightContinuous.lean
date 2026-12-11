-- Prove2me | Theorems.hex_47.hex_a2.Thm_Loeffen2008_Bridges_bvResidualRightContinuous
-- name    : Loeffen2008.Bridges.bvResidualRightContinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T23:38:43.336757+00:00
-- url     : https://prove2.me/theorems/47a2c3d9-1206-595d-90ac-0c29bd07a233
-- title:
--   Right continuity of the bounded-variation scale generator residual
-- statement:
--   For a regular bounded-variation q-scale curve, the generator residual is right-continuous at every positive reserve, without any diffuse Lévy measure assumption.
-- source:
--   Loeffen (2008), Lemma 5; https://arxiv.org/abs/0811.1862

import Mathlib
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Loeffen2008.Bridges.bvResidualRightContinuous {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hb : X.BoundedVariation) (q : ℝ) (W : ℝ → ℝ)
    (hW : IsScaleFunction X q W) (hreg : ContDiffOn ℝ 1 W (Ioi 0)) :
    ∀ x > 0, ContinuousWithinAt (fun t => X.generator W t-q*W t) (Ici x) x := by sorry
