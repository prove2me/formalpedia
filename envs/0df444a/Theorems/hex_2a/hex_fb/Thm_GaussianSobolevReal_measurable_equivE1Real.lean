-- Prove2me | Theorems.hex_2a.hex_fb.Thm_GaussianSobolevReal_measurable_equivE1Real
-- name    : GaussianSobolevReal.measurable_equivE1Real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:19:47.968118+00:00
-- url     : https://prove2.me/theorems/2afb66a6-e229-56d7-aa87-b22e562a761d
-- title:
--   Gaussian Sobolev Real: measurable equiv E1 Real
-- statement:
--   The equivE1Real is measurable.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L565-L566
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L565-L566

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure

theorem GaussianSobolevReal.measurable_equivE1Real : Measurable equivE1Real := by sorry
