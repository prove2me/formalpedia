-- Prove2me | Theorems.hex_14.hex_16.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerTerm_eq_rpow_ba999da0ab92
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerTerm_eq_rpow_ba999da0ab92
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:12.069898+00:00
-- url     : https://prove2.me/theorems/14167faa-b96b-5996-92b7-0af757290f0a
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg kronecker Term eq rpow ba999da0ab92: P2 M Ground Theory Heights  Heights Chowla Selberg kronecker Term eq rpow ba999da0ab92
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg kronecker Term eq rpow ba999da0ab92 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg kronecker Term eq rpow ba999da0ab92 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PKroneckerSplit.lean#L36-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PKroneckerSplit.lean#L36-L44

import Mathlib
import Definitions.hex_51.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_KroneckerSplitStatement
import Definitions.hex_5d.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PKroneckerSplit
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
open Filter Topology
open scoped Real UpperHalfPlane ModularForm
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerTerm_eq_rpow_ba999da0ab92 (τ : ℍ) (s : ℝ) (m n : ℤ) :
    τ.im ^ s / ‖(m : ℂ) * τ + n‖ ^ (2 * s) =
      τ.im ^ s * (((n : ℝ) + m * τ.re) ^ 2 + (m * τ.im) ^ 2) ^ (-s) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«kroneckerTerm_eq_rpow» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerTerm_eq_rpow_ba999da0ab92
