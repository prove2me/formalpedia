-- Prove2me | Theorems.hex_0e.hex_d2.Thm_GaussianSobolevReal_continuous_equivE1Real
-- name    : GaussianSobolevReal.continuous_equivE1Real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:19:44.813814+00:00
-- url     : https://prove2.me/theorems/0ed2c2eb-f5df-58d9-ad0c-125f43976dbb
-- title:
--   Gaussian Sobolev Real: continuous equiv E1 Real
-- statement:
--   The equivE1Real is continuous.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L557-L558
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L557-L558

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure

theorem GaussianSobolevReal.continuous_equivE1Real : Continuous equivE1Real := by sorry
