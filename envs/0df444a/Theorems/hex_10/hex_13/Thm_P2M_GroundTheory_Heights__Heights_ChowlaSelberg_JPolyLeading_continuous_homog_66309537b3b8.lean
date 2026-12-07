-- Prove2me | Theorems.hex_10.hex_13.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_JPolyLeading_continuous_homog_66309537b3b8
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_JPolyLeading_continuous_homog_66309537b3b8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:10:53.218683+00:00
-- url     : https://prove2.me/theorems/101351d9-ea9b-514c-b571-7f05f82b4200
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg JPoly Leading continuous homog 66309537b3b8: P2 M Ground Theory Heights  Heights Chowla Selberg JPoly Leading continuous homog 66309537b3b8
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg JPoly Leading continuous homog 66309537b3b8 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg JPoly Leading continuous homog 66309537b3b8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PJPolyLeading.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PJPolyLeading.lean#L16-L18

import Mathlib
import Definitions.hex_0c.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_JPolyLeading
import Definitions.hex_99.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PJQExpansion
import Definitions.hex_47.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PLevelOneQExpansion
import Definitions.hex_62.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PJPolyLeading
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
open UpperHalfPlane ModularForm GroundTheory.Global.Elliptic Polynomial Filter Topology
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_JPolyLeading_continuous_homog_66309537b3b8 (Q : ℤ[X]) : Continuous (JPolyLeading.homog Q) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«JPolyLeading».«continuous_homog» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_JPolyLeading_continuous_homog_66309537b3b8
