-- Prove2me | Theorems.hex_1a.hex_86.Thm_Ehrhart_TorusDeckGraphAdjoint_complexDeckPeriodization_scalar_memLp
-- name    : Ehrhart.TorusDeckGraphAdjoint.complexDeckPeriodization_scalar_memLp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:01.857667+00:00
-- url     : https://prove2.me/theorems/1a864294-16cc-4c64-9930-9365bec92bf6
-- title:
--   Ehrhart.TorusDeckGraphAdjoint.complexDeckPeriodization_scalar_memLp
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
open Ehrhart.TorusDeckGraphAdjoint
open Set Function Filter MeasureTheory Matrix
open WeightedTorusHilbert ComplexKillingSaturationBridge MatrixTorusBochnerIdentity
open WeightedTorusDolbeault WeightedTorusBrascampLieb TorusDeckPeriodization TorusDeckCompactSupport
open scoped BigOperators ENNReal ComplexConjugate InnerProductSpace
  MatrixOrder Topology ContDiff Convolution

theorem Ehrhart.TorusDeckGraphAdjoint.complexDeckPeriodization_scalar_memLp
    {n : ℕ}
    {a : LogTorus n → ℝ}
    (ha : Continuous a)
    {ψ : TorusCharacters.LogSpace n → ℂ}
    (hψ : ContDiff ℝ 3 ψ)
    (hψcompact : HasCompactSupport ψ) :
    MemLp
      (torusScalarRepresentative (complexDeckPeriodization ψ)) 2
      (angularWeightedTorusMeasure a) := by sorry
