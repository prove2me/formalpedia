-- Prove2me | Theorems.hex_35.hex_32.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioHolo_esymm_cons_succ_c41cd661a9e3
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioHolo_esymm_cons_succ_c41cd661a9e3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:17:22.372994+00:00
-- url     : https://prove2.me/theorems/3532e4fe-91d8-572d-a213-1d3f878c0742
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Holo esymm cons succ c41cd661a9e3: P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Holo esymm cons succ c41cd661a9e3
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Holo esymm cons succ c41cd661a9e3 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Holo esymm cons succ c41cd661a9e3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PHeckeRatioHolo.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PHeckeRatioHolo.lean#L30-L33

import Mathlib
import Definitions.hex_b5.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_HeckeRatioHolo
import Definitions.hex_6f.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PHeckeRatioHolo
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
open UpperHalfPlane ModularForm
open scoped Manifold
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.HeckeRatioHolo

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioHolo_esymm_cons_succ_c41cd661a9e3 {R : Type*} [CommSemiring R] (a : R) (s : Multiset R) (k : ℕ) :
    (a ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + a * s.esymm k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«HeckeRatioHolo».«esymm_cons_succ» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioHolo_esymm_cons_succ_c41cd661a9e3
