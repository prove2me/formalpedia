-- Prove2me | Theorems.hex_06.hex_51.Thm_GaussianSobolev_fderiv_norm_div_bound
-- name    : GaussianSobolev.fderiv_norm_div_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:11:21.898382+00:00
-- url     : https://prove2.me/theorems/0651fc2b-9bca-59a9-a82f-d9e3ea57be03
-- title:
--   Gaussian Sobolev: fderiv norm div bound
-- statement:
--   The norm function scaled by 1/R has fderiv with operator norm at most 1/R.
--       Proof: ‖·‖/R is (1/R)-Lipschitz, so its fderiv has operator norm ≤ 1/R.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Cutoff.lean#L81-L94
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Cutoff.lean#L81-L94

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}

theorem GaussianSobolev.fderiv_norm_div_bound {R : ℝ} (hR : 0 < R) (x : E n) :
    ‖fderiv ℝ (fun y : E n => ‖y‖ / R) x‖ ≤ 1 / R := by sorry
