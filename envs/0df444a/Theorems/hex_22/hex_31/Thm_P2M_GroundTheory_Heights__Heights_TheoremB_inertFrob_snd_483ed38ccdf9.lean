-- Prove2me | Theorems.hex_22.hex_31.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_inertFrob_snd_483ed38ccdf9
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_inertFrob_snd_483ed38ccdf9
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:53:54.313826+00:00
-- url     : https://prove2.me/theorems/2231a678-51ef-5905-93d4-9a40ce70e8db
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B inert Frob snd 483ed38ccdf9: P2 M Ground Theory Heights  Heights Theorem B inert Frob snd 483ed38ccdf9
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B inert Frob snd 483ed38ccdf9 construction uses the P2 M Ground Theory Heights  Heights Theorem B inert Frob snd 483ed38ccdf9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PKaPInert.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PKaPInert.lean#L11-L21

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_59.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PKaPInert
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

theorem P2M_GroundTheory_Heights__Heights_TheoremB_inertFrob_snd_483ed38ccdf9 {d : IndexData} {φ : Equiv.Perm (Emb d)} (hφ : IsFrobLike d φ)
    (hi : IsInertFrob d φ) (e : Emb d) : (φ e).2 = !e.2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«inertFrob_snd» := P2M_GroundTheory_Heights__Heights_TheoremB_inertFrob_snd_483ed38ccdf9
