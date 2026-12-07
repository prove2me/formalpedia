-- Prove2me | Theorems.hex_31.hex_66.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioPoleOrders_esymm_card_caa13e7b4a35
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioPoleOrders_esymm_card_caa13e7b4a35
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:55.627843+00:00
-- url     : https://prove2.me/theorems/31662da8-16bb-5a3f-a21e-5764a17e3faa
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Pole Orders esymm card caa13e7b4a35: P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Pole Orders esymm card caa13e7b4a35
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Pole Orders esymm card caa13e7b4a35 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Pole Orders esymm card caa13e7b4a35 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PHeckeRatioPoleOrders.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PHeckeRatioPoleOrders.lean#L22-L24

import Mathlib
import Definitions.hex_4e.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_HeckeRatioPoleOrders
import Definitions.hex_6f.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PHeckeRatioPoleOrders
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
open UpperHalfPlane Filter Topology Complex
open scoped Real
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.HeckeRatioPoleOrders

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioPoleOrders_esymm_card_caa13e7b4a35 {R : Type*} [CommSemiring R] (s : Multiset R) :
    s.esymm (Multiset.card s) = s.prod := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«HeckeRatioPoleOrders».«esymm_card» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioPoleOrders_esymm_card_caa13e7b4a35
