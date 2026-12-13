-- Prove2me | solution 2 for Ehrhart.BergmanJetPortmanteauActualUpperTailBridge.continuous_sourcePositiveJointTimePoint_fixed
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:26:41.330332+00:00
-- url     : https://prove2.me/submissions/abef6cf1-668e-4718-904c-0c3d4dfb7036

import Mathlib
import Definitions.hex_cf.hex_c0.Def_EhrhartVolumeInequality
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] _p2m_local_instance_3610026555_5
noncomputable section
open Ehrhart
open Set MeasureTheory
open scoped BigOperators ENNReal
open Ehrhart.BergmanJetPortmanteauActualUpperTailBridge
open Set Function Filter MeasureTheory
open TorusCharacters WeightedTorusHilbert WeightedTorusDistributionBridge
open WeightedTorusGraphWeakBridge JetEnvelopeRightDerivative EnvelopeSpatialPeriodicity
open MomentOptimizer MomentTargetGeodesic MomentFirstVariation BergmanJetUpperEnvelope
open BergmanJetSpatialPeriodicity BergmanJetPortmanteauSlopeBridge
open scoped BigOperators ENNReal NNReal Topology
theorem solution
    {n : ℕ} (t : ℝ) (ht : 0 < t) :
    Continuous
      (fun z : LogSpace n => sourcePositiveJointTimePoint z t ht) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold LogSpace; try unfold sourcePositiveJointTimePoint; first | fun_prop | continuity | measurability | simp_all | aesop)
