-- Prove2me | Theorems.hex_12.hex_19.Thm_GlobalTheory_TamOne_card_suMat_split
-- name    : GlobalTheory.TamOne.card_suMat_split
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:00:42.389132+00:00
-- url     : https://prove2.me/theorems/1219fe7a-11e5-52e2-84b5-615059255e89
-- title:
--   Tam One: card su Mat split
-- statement:
--   The Tam One construction uses the card su Mat split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardSpecialUnitarySplitEqSL.lean#L154-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardSpecialUnitarySplitEqSL.lean#L154-L182

import Mathlib
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_56.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardSpecialUnitarySplitEqSL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped Pointwise
open GlobalTheory GlobalTheory.TamOne

theorem GlobalTheory.TamOne.card_suMat_split : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ), GlobalTheory.UCls.Unr E →
    ∀ v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)), ¬ (extIdeal (E := E) v).IsPrime →
    Nat.card (suMat (𝓞 E ⧸ extIdeal v) (resConj v) r) =
      Nat.card (Matrix.SpecialLinearGroup (Fin r) (𝓞 (maximalRealSubfield E) ⧸ v.asIdeal)) := by sorry
