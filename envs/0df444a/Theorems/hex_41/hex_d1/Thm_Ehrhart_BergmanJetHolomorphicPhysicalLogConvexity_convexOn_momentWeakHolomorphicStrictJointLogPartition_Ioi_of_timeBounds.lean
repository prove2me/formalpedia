-- Prove2me | Theorems.hex_41.hex_d1.Thm_Ehrhart_BergmanJetHolomorphicPhysicalLogConvexity_convexOn_momentWeakHolomorphicStrictJointLogPartition_Ioi_of_timeBounds
-- name    : Ehrhart.BergmanJetHolomorphicPhysicalLogConvexity.convexOn_momentWeakHolomorphicStrictJointLogPartition_Ioi_of_timeBounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:09.94113+00:00
-- url     : https://prove2.me/theorems/41d1b465-5457-4351-b269-1913a8ec9129
-- title:
--   Ehrhart.BergmanJetHolomorphicPhysicalLogConvexity.convexOn_momentWeakHolomorphicStrictJointLogPartition_Ioi_of_timeBounds
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | EhrhartVolumeInequality | external Lean 4.33.1 validation; bundle SHA256 7150ea60aef8441515028279454832b05d0f964f3966505d147b2c1d8afe9763

import Mathlib
import Definitions.hex_cf.hex_c0.Def_EhrhartVolumeInequality
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] _p2m_local_instance_3610026555_5
noncomputable section
open Ehrhart
open Set MeasureTheory
open scoped BigOperators ENNReal
open Ehrhart.BergmanJetHolomorphicPhysicalLogConvexity
open Set Function Filter MeasureTheory Metric Matrix
open TorusCharacters WeightedTorusHilbert JetEnvelopeSlopeConvergence
open JetEnvelopeGlobalPlurisubharmonic JetEnvelopeRightDerivative LogPartitionConvexity
open JointHolomorphicLaurentFourierCompatibility EnvelopeSmoothing EnvelopeGeneralTorusDescent
open EqualitySaturatingKillingPaths ComplexKillingSaturationBridge WeightedDolbeaultBochnerIdentity
open MatrixTorusBochnerIdentity MatrixTorusBochnerCoreApproximation WeightedTorusDolbeault
open WeightedTorusBrascampLieb MatrixTorusDolbeaultGraph RadialSchurBlock TorusDeckGraphAdjoint
open RadialPhysicalInverseSquareRootEnergy MomentOptimizer MomentTargetGeodesic MomentFirstVariation
open BergmanJetJointHolomorphicStrictSchur BergmanJetJointHolomorphicFullLeviSchur
open BergmanJetHolomorphicPhysicalMeasure BergmanJetHolomorphicPhysicalSupport
open BergmanJetJointHolomorphicPhysicalApproximation BergmanJetJointHolomorphicTimeDerivativeBounds
open TorusHomogeneousBrascampLieb
open scoped BigOperators ENNReal ComplexConjugate ComplexOrder
  MatrixOrder InnerProductSpace Topology ContDiff

theorem Ehrhart.BergmanJetHolomorphicPhysicalLogConvexity.convexOn_momentWeakHolomorphicStrictJointLogPartition_Ioi_of_timeBounds
    {n : ℕ} (K : CenteredBody n)
    (F : SourceFiniteEnergyPotential K)
    (htransport : finiteEnergySourceGradientPushforward F =
      normalizedTargetBodyMeasure K)
    (p : LogSpace n) (ε : ℝ)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (k : ℕ)
    (hvbound : ∀ (t : ℝ), 0 < t → ∃ B : ℝ,
      ∀ u ∈ Metric.ball t (t / 2),
        ∀ q : LogTorus n,
          |jointSourceTorusVelocity
            (momentWeakHolomorphicStrictJointCoverWeight
              K F htransport p ε k) u q| ≤ B)
    (hjbound : ∀ (t : ℝ), 0 < t → ∃ J : ℝ,
      ∀ u ∈ Metric.ball t (t / 2),
        ∀ q : LogTorus n,
          |jointSourceTorusAcceleration
            (momentWeakHolomorphicStrictJointCoverWeight
              K F htransport p ε k) u q| ≤ J) :
    ConvexOn ℝ (Set.Ioi 0)
      (sourceLogPartition
        (momentWeakHolomorphicStrictJointTorusWeight
          K F htransport p ε k)) := by sorry
