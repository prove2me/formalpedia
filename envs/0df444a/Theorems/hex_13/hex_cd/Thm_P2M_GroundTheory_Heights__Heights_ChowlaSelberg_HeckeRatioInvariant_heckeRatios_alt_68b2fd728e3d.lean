-- Prove2me | Theorems.hex_13.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_heckeRatios_alt_68b2fd728e3d
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_heckeRatios_alt_68b2fd728e3d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:18:09.894994+00:00
-- url     : https://prove2.me/theorems/13cd5f9a-420b-5907-bcb7-8d7ab6a4e889
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Invariant hecke Ratios alt 68b2fd728e3d: P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Invariant hecke Ratios alt 68b2fd
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Invariant hecke Ratios alt 68b2fd728e3d construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Invariant hecke Ratios alt 68b2fd728e3d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PHeckeRatioInvariant.lean#L46-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PHeckeRatioInvariant.lean#L46-L70

import Mathlib
import Definitions.hex_34.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_HeckeRatioInvariant
import Definitions.hex_0d.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PHeckeRatioInvariant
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

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_heckeRatios_alt_68b2fd728e3d (n : ℕ+) (τ : ℍ) :
    heckeRatios n (ModularGroup.T • τ) = heckeRatios n τ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«HeckeRatioInvariant».«heckeRatios_alt» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_heckeRatios_alt_68b2fd728e3d
