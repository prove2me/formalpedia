-- Prove2me | Theorems.hex_04.hex_a0.Thm_Ehrhart_TorusHomogeneousBrascampLieb_torusFunctionBarPartialRepresentative_angularSourceFreeScalarRadialGraphTest
-- name    : Ehrhart.TorusHomogeneousBrascampLieb.torusFunctionBarPartialRepresentative_angularSourceFreeScalarRadialGraphTest
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:08.235634+00:00
-- url     : https://prove2.me/theorems/04a0404a-fc87-4d7e-a904-1e5d7bd2731c
-- title:
--   Ehrhart.TorusHomogeneousBrascampLieb.torusFunctionBarPartialRepresentative_angularSourceFreeScalarRadialGraphTest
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
open Ehrhart.TorusHomogeneousBrascampLieb
open Set Function Filter MeasureTheory Matrix
open TorusCharacters WeightedTorusHilbert WeightedBrascampLieb WeightedResolventConstantCore
open EqualitySaturatingKillingPaths ComplexKillingSaturationBridge WeightedDolbeaultBochnerIdentity
open MatrixTorusBochnerIdentity MatrixTorusBochnerCoreDensity MatrixTorusBochnerCoreApproximation
open MatrixTorusBochnerCoreConvergence WeightedTorusDolbeault WeightedTorusBrascampLieb
open MatrixTorusDolbeaultGraph TorusDeckGraphAdjoint TorusFriedrichsCutoff
open RadialPhysicalVelocityCompactGraph RadialPhysicalInverseSquareRootEnergy
open RadialPhysicalResolventRootCutoffPairing RadialPhysicalResolventDefectReduction
open TorusHomogeneousWeakResolventRootCoercivity
open scoped BigOperators ENNReal ComplexConjugate ComplexOrder
  MatrixOrder InnerProductSpace Topology ContDiff

theorem Ehrhart.TorusHomogeneousBrascampLieb.torusFunctionBarPartialRepresentative_angularSourceFreeScalarRadialGraphTest
    {n : ℕ} {U : LogSpace n → ℂ} (hU : ContDiff ℝ 3 U)
    (m : ℕ) (q : LogTorus n) :
    torusFunctionBarPartialRepresentative
      (angularSourceFreeScalarRadialGraphTest U m) q =
      (sourceRadialCutoff m q : ℂ) •
        torusFunctionBarPartialRepresentative U q +
      angularSourceFreeScalarCutoffGradient U m q := by sorry
