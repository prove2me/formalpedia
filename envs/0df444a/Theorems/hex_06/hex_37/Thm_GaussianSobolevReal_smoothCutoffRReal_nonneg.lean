-- Prove2me | Theorems.hex_06.hex_37.Thm_GaussianSobolevReal_smoothCutoffRReal_nonneg
-- name    : GaussianSobolevReal.smoothCutoffRReal_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:46:04.589125+00:00
-- url     : https://prove2.me/theorems/0637178c-3d6e-5a63-8a7a-750ece026c18
-- title:
--   Gaussian Sobolev Real: smooth Cutoff RReal nonneg
-- statement:
--   The Gaussian Sobolev Real construction uses the smooth Cutoff RReal nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L402-L403
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L402-L403

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure

theorem GaussianSobolevReal.smoothCutoffRReal_nonneg (R : ℝ) (x : ℝ) : 0 ≤ smoothCutoffRReal R x := by sorry
