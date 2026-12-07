-- Prove2me | Theorems.hex_17.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerRow_neg_d7bc87ba6832
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerRow_neg_d7bc87ba6832
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:07.971452+00:00
-- url     : https://prove2.me/theorems/17c2fff6-7c05-5809-8646-6454558e036b
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg kronecker Row neg d7bc87ba6832: P2 M Ground Theory Heights  Heights Chowla Selberg kronecker Row neg d7bc87ba6832
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg kronecker Row neg d7bc87ba6832 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg kronecker Row neg d7bc87ba6832 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PKroneckerSplit.lean#L81-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PKroneckerSplit.lean#L81-L85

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

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerRow_neg_d7bc87ba6832 (τ : ℍ) (s : ℝ) (m : ℤ) :
    ∑' n : ℤ, τ.im ^ s / ‖((-m : ℤ) : ℂ) * τ + n‖ ^ (2 * s) =
      ∑' n : ℤ, τ.im ^ s / ‖(m : ℂ) * τ + n‖ ^ (2 * s) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«kroneckerRow_neg» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerRow_neg_d7bc87ba6832
