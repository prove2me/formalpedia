-- Prove2me | solution 2 for Ehrhart.WeightedTorusDistributionBridge.continuous_realRadialWeight
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:01:42.561612+00:00
-- url     : https://prove2.me/submissions/9d8e21ed-cdea-4ae8-9059-83a335a6fb12

import Mathlib
import Definitions.hex_cf.hex_c0.Def_EhrhartVolumeInequality
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] _p2m_local_instance_3610026555_5
noncomputable section
open Ehrhart
open Set MeasureTheory
open scoped BigOperators ENNReal
open Ehrhart.WeightedTorusDistributionBridge
open Set Function MeasureTheory Filter
open scoped BigOperators ENNReal InnerProductSpace Topology Convolution
attribute [local instance] Ehrhart.WeightedTorusDistributionBridge._p2m_local_instance_3610026555_18903
attribute [local instance] Ehrhart.WeightedTorusDistributionBridge._p2m_local_instance_3610026555_18906
theorem solution {n k : ℕ}
    {φ : Space n → ℝ} (hφ : Continuous φ) :
    Continuous
      (fun z : WeightedTorusHilbert.LogTorus n =>
        Real.exp (-(k : ℝ) * φ z.1)) := by 
  first | continuity | measurability | simp
