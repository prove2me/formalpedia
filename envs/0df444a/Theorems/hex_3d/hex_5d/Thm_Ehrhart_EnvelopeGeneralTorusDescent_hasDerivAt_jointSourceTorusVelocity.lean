-- Prove2me | Theorems.hex_3d.hex_5d.Thm_Ehrhart_EnvelopeGeneralTorusDescent_hasDerivAt_jointSourceTorusVelocity
-- name    : Ehrhart.EnvelopeGeneralTorusDescent.hasDerivAt_jointSourceTorusVelocity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:00.136627+00:00
-- url     : https://prove2.me/theorems/3d5db164-4349-49da-81b3-839991e43bb3
-- title:
--   Ehrhart.EnvelopeGeneralTorusDescent.hasDerivAt_jointSourceTorusVelocity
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
open Ehrhart.EnvelopeGeneralTorusDescent
open Set Function Filter MeasureTheory
open ComplexKillingSaturationBridge MatrixTorusBochnerIdentity JetEnvelopeGlobalPlurisubharmonic
open JetEnvelopeRightDerivative EnvelopeSmoothing EnvelopeTorusDescent
open scoped Topology ContDiff

theorem Ehrhart.EnvelopeGeneralTorusDescent.hasDerivAt_jointSourceTorusVelocity {n : ℕ}
    {F : SourceJointComplexCover n → ℝ}
    (hF : ContDiff ℝ 2 F)
    (t : ℝ) (q : WeightedTorusHilbert.LogTorus n) :
    HasDerivAt (fun s : ℝ => jointSourceTorusVelocity F s q)
      (jointSourceTorusAcceleration F t q) t := by sorry
