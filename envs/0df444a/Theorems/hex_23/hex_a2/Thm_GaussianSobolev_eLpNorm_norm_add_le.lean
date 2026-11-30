-- Prove2me | Theorems.hex_23.hex_a2.Thm_GaussianSobolev_eLpNorm_norm_add_le
-- name    : GaussianSobolev.eLpNorm_norm_add_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:11:32.600533+00:00
-- url     : https://prove2.me/theorems/23a2c524-5584-5971-bfbd-928c8aef6e42
-- title:
--   Gaussian Sobolev: e Lp Norm norm add le
-- statement:
--   Helper for triangle inequality with norm composition.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Cutoff.lean#L812-L823
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Cutoff.lean#L812-L823

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
set_option maxHeartbeats 2000000

theorem GaussianSobolev.eLpNorm_norm_add_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E] {f g : α → E}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x => ‖f x‖ + ‖g x‖) 2 μ ≤ eLpNorm f 2 μ + eLpNorm g 2 μ := by sorry
