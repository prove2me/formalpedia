-- Prove2me | Theorems.hex_39.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioPoleOrders_discriminant_eq_587a90f8a697
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioPoleOrders_discriminant_eq_587a90f8a697
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:02.871682+00:00
-- url     : https://prove2.me/theorems/39c2b074-f001-5dd8-8acc-a8779d190a4a
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Pole Orders discriminant eq 587a90f8a697: P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Pole Orders discriminant eq 587a
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Pole Orders discriminant eq 587a90f8a697 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Pole Orders discriminant eq 587a90f8a697 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PHeckeRatioPoleOrders.lean#L58-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PHeckeRatioPoleOrders.lean#L58-L60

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

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioPoleOrders_discriminant_eq_587a90f8a697 (z : ℍ) :
    ModularForm.discriminant z = Function.Periodic.qParam 1 z * unitPart z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«HeckeRatioPoleOrders».«discriminant_eq» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioPoleOrders_discriminant_eq_587a90f8a697
