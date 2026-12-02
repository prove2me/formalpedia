-- Prove2me | Theorems.hex_21.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_UnbranchedPartConnected_isPreconnected_ne_zero_226143165e51
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_UnbranchedPartConnected_isPreconnected_ne_zero_226143165e51
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:43:37.253156+00:00
-- url     : https://prove2.me/theorems/21f8563c-8d66-5780-8c27-6f179a1b7cbb
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Unbranched Part Connected is Preconnected ne zero 226143165e51: P2 M Ground Theory Heights  Heights Hilbert Samuel Unbranched Part Connected is Preco
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Unbranched Part Connected is Preconnected ne zero 226143165e51 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Unbranched Part Connected is Preconnected ne zero 226143165e51 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IrreducibleConnected/PUnbranchedPartConnected.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IrreducibleConnected/PUnbranchedPartConnected.lean#L13-L17

import Mathlib
import Definitions.hex_88.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IrreducibleConnected_StatementsUnbranched
import Definitions.hex_66.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IrreducibleConnected_StClopenPieceSheetCount
import Definitions.hex_b4.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IrreducibleConnected_StPrimeCoverPieceSheets
import Definitions.hex_5b.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_Assembly
import Definitions.hex_e3.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PManifoldZerosComplementConnected
import Definitions.hex_b2.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IrreducibleConnected_PUnbranchedPartConnected
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial Matrix

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_UnbranchedPartConnected_isPreconnected_ne_zero_226143165e51 {d : ℕ} (Q : MvPolynomial (Fin d) ℂ) :
    IsPreconnected {y : Fin d → ℂ | eval y Q ≠ 0} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«UnbranchedPartConnected».«isPreconnected_ne_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_UnbranchedPartConnected_isPreconnected_ne_zero_226143165e51
