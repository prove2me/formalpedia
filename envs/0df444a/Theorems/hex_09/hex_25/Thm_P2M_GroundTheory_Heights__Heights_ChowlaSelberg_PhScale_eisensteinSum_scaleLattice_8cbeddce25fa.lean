-- Prove2me | Theorems.hex_09.hex_25.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PhScale_eisensteinSum_scaleLattice_8cbeddce25fa
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PhScale_eisensteinSum_scaleLattice_8cbeddce25fa
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:02:57.447552+00:00
-- url     : https://prove2.me/theorems/09253a4d-e236-5cae-9d4b-56b67cb5339e
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Ph Scale eisenstein Sum scale Lattice 8cbeddce25fa: P2 M Ground Theory Heights  Heights Chowla Selberg Ph Scale eisenstein Sum scale Lattice 8cbeddce
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Ph Scale eisenstein Sum scale Lattice 8cbeddce25fa construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Ph Scale eisenstein Sum scale Lattice 8cbeddce25fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PPhScale.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PPhScale.lean#L13-L23

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_99.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PPhScale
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
open GroundTheory.Global.Elliptic
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.PhScale

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PhScale_eisensteinSum_scaleLattice_8cbeddce25fa (Λ : Submodule ℤ ℂ) {c : ℂ} (hc : c ≠ 0) (n : ℕ) :
    eisensteinSum (scaleLattice c Λ) n = (c ^ n)⁻¹ * eisensteinSum Λ n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«PhScale».«eisensteinSum_scaleLattice» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PhScale_eisensteinSum_scaleLattice_8cbeddce25fa
