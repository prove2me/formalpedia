-- Prove2me | Theorems.hex_35.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_summable_kroneckerTerm_97dd1f91401a
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_summable_kroneckerTerm_97dd1f91401a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:01.427486+00:00
-- url     : https://prove2.me/theorems/350fe200-54cf-5b3f-ad3b-77c0e1cff55c
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg summable kronecker Term 97dd1f91401a: P2 M Ground Theory Heights  Heights Chowla Selberg summable kronecker Term 97dd1f91401a
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg summable kronecker Term 97dd1f91401a construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg summable kronecker Term 97dd1f91401a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PKroneckerSplit.lean#L20-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PKroneckerSplit.lean#L20-L34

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

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_summable_kroneckerTerm_97dd1f91401a (τ : ℍ) {s : ℝ} (hs : 1 < s) :
    Summable fun p : ℤ × ℤ ↦ τ.im ^ s / ‖(p.1 : ℂ) * τ + p.2‖ ^ (2 * s) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«summable_kroneckerTerm» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_summable_kroneckerTerm_97dd1f91401a
