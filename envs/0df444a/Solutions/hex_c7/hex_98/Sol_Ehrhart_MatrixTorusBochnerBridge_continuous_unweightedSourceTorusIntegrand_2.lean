-- Prove2me | solution 2 for Ehrhart.MatrixTorusBochnerBridge.continuous_unweightedSourceTorusIntegrand
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:58:36.835484+00:00
-- url     : https://prove2.me/submissions/7132a5f7-154b-46ce-ab31-74cb7273cac4

import Mathlib
import Definitions.hex_cf.hex_c0.Def_EhrhartVolumeInequality
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] _p2m_local_instance_3610026555_5
noncomputable section
open Ehrhart
open Set MeasureTheory
open scoped BigOperators ENNReal
open Ehrhart.MatrixTorusBochnerBridge
open Set Function MeasureTheory Filter Matrix
open WeightedTorusHilbert EqualitySaturatingKillingPaths WeightedTorusDistributionBridge
open WeightedDolbeaultBochnerIdentity
open scoped BigOperators ENNReal ComplexConjugate InnerProductSpace
  Topology ContDiff
theorem solution
    {n : ℕ} {φ : Space n → ℝ}
    (hφ : Continuous φ)
    {f : WeightedTorusHilbert.LogTorus n → ℂ}
    (hf : Continuous f) :
    Continuous (unweightedSourceTorusIntegrand φ f) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold unweightedSourceTorusIntegrand; first | fun_prop | continuity | measurability | simp_all | aesop)
