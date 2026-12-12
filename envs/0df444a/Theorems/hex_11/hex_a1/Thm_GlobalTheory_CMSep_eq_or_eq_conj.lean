-- Prove2me | Theorems.hex_11.hex_a1.Thm_GlobalTheory_CMSep_eq_or_eq_conj
-- name    : GlobalTheory.CMSep.eq_or_eq_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:06:08.327895+00:00
-- url     : https://prove2.me/theorems/11a17d93-0cbc-5f83-b78b-7cce59ed77ec
-- title:
--   CMSep: eq or eq conj
-- statement:
--   The CMSep construction uses the eq or eq conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTypeSeparatesEmbeddings.lean#L24-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTypeSeparatesEmbeddings.lean#L24-L36

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_81.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeSeparatesEmbeddings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CMVal GlobalTheory.LatJet
open GlobalTheory GlobalTheory.CMSep
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CMSep.eq_or_eq_conj {f g : E →+* ℂ} (h : ∀ x : FR E, f (x : E) = g (x : E)) :
    g = f ∨ g = ComplexEmbedding.conjugate f := by sorry
