-- Prove2me | Theorems.hex_2b.hex_99.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_map_range_succ_eq_cons_65cc08631cf8
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_map_range_succ_eq_cons_65cc08631cf8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:12:34.39984+00:00
-- url     : https://prove2.me/theorems/2b99ff2f-6d22-53f0-b1d7-6fa0a2d0da8a
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Invariant map range succ eq cons 65cc08631cf8: P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Invariant map range succ eq
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Invariant map range succ eq cons 65cc08631cf8 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Invariant map range succ eq cons 65cc08631cf8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PHeckeRatioInvariant.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PHeckeRatioInvariant.lean#L33-L37

import Mathlib
import Definitions.hex_34.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_HeckeRatioInvariant
import Definitions.hex_0d.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PHeckeRatioInvariant
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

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
open scoped MatrixGroups
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.HeckeRatioInvariant

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_map_range_succ_eq_cons_65cc08631cf8 (f : ℕ → ℂ) (m : ℕ) :
    (Multiset.range (m + 1)).map f = f 0 ::ₘ (Multiset.range m).map (fun a ↦ f (a + 1)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«HeckeRatioInvariant».«map_range_succ_eq_cons» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_map_range_succ_eq_cons_65cc08631cf8
