-- Prove2me | Theorems.hex_17.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_WUnitOffPrime_proof_cf6960cd4d49
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_WUnitOffPrime_proof_cf6960cd4d49
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:02:55.894616+00:00
-- url     : https://prove2.me/theorems/178bb7e5-67f0-5ec4-964e-5564af9c090c
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg WUnit Off Prime proof cf6960cd4d49: P2 M Ground Theory Heights  Heights Chowla Selberg WUnit Off Prime proof cf6960cd4d49
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg WUnit Off Prime proof cf6960cd4d49 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg WUnit Off Prime proof cf6960cd4d49 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PWUnitOffPrime.lean#L158-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PWUnitOffPrime.lean#L158-L223

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_08.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWUnitOffPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField NumberField.InfinitePlace Module GroundTheory.Global GroundTheory.Global.Elliptic FractionalIdeal
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K]
variable (σ : K →+* ℂ)
variable (hK : finrank ℚ K = 2) [IsTotallyComplex K]
include hK
variable [Algebra.IsQuadraticExtension ℚ K] (S : PrimeDiscriminant K)
omit hK [IsTotallyComplex K]

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_WUnitOffPrime_proof_cf6960cd4d49 (hW : WCocycle.Statement S) (hΔ : DeltaRatioIntegral.Statement)
    (hj : JIntegral.Statement S) : WUnitOffPrime.Statement S := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«WUnitOffPrime».«proof» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_WUnitOffPrime_proof_cf6960cd4d49
