-- Prove2me | Theorems.hex_27.hex_52.Thm_GaussianSobolevReal_measurePi_fin1_eq_gaussianReal
-- name    : GaussianSobolevReal.measurePi_fin1_eq_gaussianReal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:19:38.370223+00:00
-- url     : https://prove2.me/theorems/27520c4e-4614-5172-9276-cd0f797fcad4
-- title:
--   Gaussian Sobolev Real: measure Pi fin1 eq gaussian Real
-- statement:
--   The product measure Measure.pi on Fin 1 → ℝ with each coordinate being gaussianReal 0 1
--       equals gaussianReal 0 1 transported via funUnique.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L530-L550
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L530-L550

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure

theorem GaussianSobolevReal.measurePi_fin1_eq_gaussianReal :
    Measure.pi (fun _ : Fin 1 ↦ gaussianReal 0 1) =
      Measure.map (Equiv.funUnique (Fin 1) ℝ).symm (gaussianReal 0 1) := by sorry
