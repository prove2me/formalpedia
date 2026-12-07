-- Prove2me | Theorems.hex_0c.hex_75.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioPoleOrders_tendsto_mulPoint_95e914a07519
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioPoleOrders_tendsto_mulPoint_95e914a07519
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:09.959216+00:00
-- url     : https://prove2.me/theorems/0c753aae-db21-52ef-bea8-2c4eb5d849c0
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Pole Orders tendsto mul Point 95e914a07519: P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Pole Orders tendsto mul Point
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Pole Orders tendsto mul Point 95e914a07519 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Pole Orders tendsto mul Point 95e914a07519 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PHeckeRatioPoleOrders.lean#L78-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PHeckeRatioPoleOrders.lean#L78-L82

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

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioPoleOrders_tendsto_mulPoint_95e914a07519 (n : ℕ+) : Tendsto (mulPoint n) atImInfty atImInfty := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«HeckeRatioPoleOrders».«tendsto_mulPoint» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioPoleOrders_tendsto_mulPoint_95e914a07519
