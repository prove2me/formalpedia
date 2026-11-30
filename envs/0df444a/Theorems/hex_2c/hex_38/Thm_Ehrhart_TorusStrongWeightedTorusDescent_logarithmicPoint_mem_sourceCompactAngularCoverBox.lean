-- Prove2me | Theorems.hex_2c.hex_38.Thm_Ehrhart_TorusStrongWeightedTorusDescent_logarithmicPoint_mem_sourceCompactAngularCoverBox
-- name    : Ehrhart.TorusStrongWeightedTorusDescent.logarithmicPoint_mem_sourceCompactAngularCoverBox
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:03.298759+00:00
-- url     : https://prove2.me/theorems/2c383fbd-913d-435d-8ae1-97b5765b0b27
-- title:
--   Ehrhart.TorusStrongWeightedTorusDescent.logarithmicPoint_mem_sourceCompactAngularCoverBox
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
open Ehrhart.TorusStrongWeightedTorusDescent
open Set Function Filter MeasureTheory Matrix
open TorusCharacters WeightedTorusHilbert JetEnvelopeSlopeConvergence
open JointHolomorphicLaurentFourierCompatibility ComplexKillingSaturationBridge
open WeightedTorusDistributionBridge WeightedTorusClosedGraphWeakBridge MatrixTorusBochnerIdentity
open WeightedTorusDolbeault TorusWeightedCoverAdjointGreen
open scoped BigOperators ENNReal ComplexConjugate InnerProductSpace
  MatrixOrder Topology ContDiff Convolution

theorem Ehrhart.TorusStrongWeightedTorusDescent.logarithmicPoint_mem_sourceCompactAngularCoverBox
    {n : ℕ} {S : Set (LogTorus n)}
    (p : Space n × Space n)
    (hbox : p.2 ∈ angularFundamentalBox (0 : Space n))
    (hS : realTorusCoverProjection n p ∈ S) :
    logarithmicPoint p.1 p.2 ∈ sourceCompactAngularCoverBox S := by sorry
