-- Prove2me | Theorems.hex_05.hex_d0.Thm_GlobalTheory_OriginBox_basePt_inr_inl
-- name    : GlobalTheory.OriginBox.basePt_inr_inl
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T19:03:10.347531+00:00
-- url     : https://prove2.me/theorems/05d0bc8a-bfc4-5d78-a1ca-07a4ec91d9a4
-- title:
--   Origin Box: base Pt inr inl
-- statement:
--   The Origin Box construction uses the base Pt inr inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldingCharacterPhaseOriginValuationLeBox.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldingCharacterPhaseOriginValuationLeBox.lean#L21-L22

import Mathlib
import Definitions.hex_8c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliaryVectorUniformizerExponent
import Definitions.hex_5d.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingCharacterPhaseOriginValuationLeBox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
open GlobalTheory.OriginBox GlobalTheory.FunObj GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx
open GlobalTheory GlobalTheory.OriginBox
variable {k : Type} [Field k] {n n' : Type} {c : ℕ}

theorem GlobalTheory.OriginBox.basePt_inr_inl (x₀ : Matrix n n' k) (l : Fin c) (s : n') : basePt c x₀ (.inr l) (.inl s) = 0 := by sorry
