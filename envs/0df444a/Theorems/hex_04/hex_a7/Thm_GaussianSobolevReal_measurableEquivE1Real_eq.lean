-- Prove2me | Theorems.hex_04.hex_a7.Thm_GaussianSobolevReal_measurableEquivE1Real_eq
-- name    : GaussianSobolevReal.measurableEquivE1Real_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:48:09.311361+00:00
-- url     : https://prove2.me/theorems/04a79d7c-de2c-500c-b0da-524a9fb76888
-- title:
--   Gaussian Sobolev Real: measurable Equiv E1 Real eq
-- statement:
--   The MeasurableEquiv agrees with equivE1Real.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L573-L573
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L573-L573

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure

theorem GaussianSobolevReal.measurableEquivE1Real_eq : ⇑measurableEquivE1Real = equivE1Real := by sorry
