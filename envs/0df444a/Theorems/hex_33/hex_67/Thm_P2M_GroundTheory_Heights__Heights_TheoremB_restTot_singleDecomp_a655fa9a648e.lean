-- Prove2me | Theorems.hex_33.hex_67.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_restTot_singleDecomp_a655fa9a648e
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_restTot_singleDecomp_a655fa9a648e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:54:28.794326+00:00
-- url     : https://prove2.me/theorems/3367cb29-e5f3-4c08-be94-6692bb9af46d
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B rest Tot single Decomp a655fa9a648e: P2 M Ground Theory Heights  Heights Theorem B rest Tot single Decomp a655fa9a648e
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B rest Tot single Decomp a655fa9a648e construction uses the P2 M Ground Theory Heights  Heights Theorem B rest Tot single Decomp a655fa9a648e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/SingleDecompIsHomDecomp.lean#L37-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/SingleDecompIsHomDecomp.lean#L37-L50

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_24.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_SingleDecompIsHomDecomp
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

theorem P2M_GroundTheory_Heights__Heights_TheoremB_restTot_singleDecomp_a655fa9a648e (d : IndexData) (S : EndSystem d) (B0 : ℕ) (τ : Fin d.f)
    (Q : XPoly d) : restTot S B0 (singleDecomp d τ Q) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«restTot_singleDecomp» := P2M_GroundTheory_Heights__Heights_TheoremB_restTot_singleDecomp_a655fa9a648e
