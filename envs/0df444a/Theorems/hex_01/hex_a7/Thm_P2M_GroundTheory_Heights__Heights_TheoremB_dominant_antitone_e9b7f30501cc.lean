-- Prove2me | Theorems.hex_01.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_dominant_antitone_e9b7f30501cc
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_dominant_antitone_e9b7f30501cc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:54:13.514876+00:00
-- url     : https://prove2.me/theorems/01a7f6bf-1349-5cad-807f-5abe757cdb4a
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B dominant antitone e9b7f30501cc: P2 M Ground Theory Heights  Heights Theorem B dominant antitone e9b7f30501cc
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B dominant antitone e9b7f30501cc construction uses the P2 M Ground Theory Heights  Heights Theorem B dominant antitone e9b7f30501cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PCBounds.lean#L11-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PCBounds.lean#L11-L30

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_eb.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PCBounds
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
open Finset

theorem P2M_GroundTheory_Heights__Heights_TheoremB_dominant_antitone_e9b7f30501cc (d : IndexData) (u : Weight d) (hu : IsDominant d u) (τ : Fin d.f) :
    ∀ i l : Fin d.N, i.val ≤ l.val → u (τ, l) ≤ u (τ, i) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«dominant_antitone» := P2M_GroundTheory_Heights__Heights_TheoremB_dominant_antitone_e9b7f30501cc
