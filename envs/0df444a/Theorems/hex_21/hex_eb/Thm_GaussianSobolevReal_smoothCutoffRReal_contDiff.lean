-- Prove2me | Theorems.hex_21.hex_eb.Thm_GaussianSobolevReal_smoothCutoffRReal_contDiff
-- name    : GaussianSobolevReal.smoothCutoffRReal_contDiff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:47:17.438121+00:00
-- url     : https://prove2.me/theorems/21eb8a80-5436-52e9-bed6-ce1edaa7d5f0
-- title:
--   Gaussian Sobolev Real: smooth Cutoff RReal cont Diff
-- statement:
--   The Gaussian Sobolev Real construction uses the smooth Cutoff RReal cont Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L408-L455
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L408-L455

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure

theorem GaussianSobolevReal.smoothCutoffRReal_contDiff {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothCutoffRReal R) := by sorry
