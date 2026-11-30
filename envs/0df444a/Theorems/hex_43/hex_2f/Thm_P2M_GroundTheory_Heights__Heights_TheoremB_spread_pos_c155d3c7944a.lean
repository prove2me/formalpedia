-- Prove2me | Theorems.hex_43.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_spread_pos_c155d3c7944a
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_spread_pos_c155d3c7944a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:56:54.189587+00:00
-- url     : https://prove2.me/theorems/432f5f8e-7212-525d-935e-012263ca1de4
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B spread pos c155d3c7944a: P2 M Ground Theory Heights  Heights Theorem B spread pos c155d3c7944a
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B spread pos c155d3c7944a construction uses the P2 M Ground Theory Heights  Heights Theorem B spread pos c155d3c7944a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/LineFIsHomogeneous.lean#L22-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/LineFIsHomogeneous.lean#L22-L33

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_99.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsHomDecomp
import Definitions.hex_78.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_RecordEigenInputs
import Definitions.hex_09.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_LineFIsHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset Filter Topology

theorem P2M_GroundTheory_Heights__Heights_TheoremB_spread_pos_c155d3c7944a {d : IndexData} {u : Weight d} (hu : IsRegular d u) (τ : Fin d.f) :
    0 < spread d u τ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«spread_pos» := P2M_GroundTheory_Heights__Heights_TheoremB_spread_pos_c155d3c7944a
