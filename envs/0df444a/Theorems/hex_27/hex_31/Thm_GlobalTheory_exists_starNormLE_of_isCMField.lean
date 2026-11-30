-- Prove2me | Theorems.hex_27.hex_31.Thm_GlobalTheory_exists_starNormLE_of_isCMField
-- name    : GlobalTheory.exists_starNormLE_of_isCMField
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:48:59.020245+00:00
-- url     : https://prove2.me/theorems/2731759d-4359-5025-8f77-eda244012e38
-- title:
--   Global Theory: exists star Norm LE of is CMField
-- statement:
--   The Global Theory construction uses the exists star Norm LE of is CMField property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/ExistsStarNormLEOfIsCMField.lean#L206-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/ExistsStarNormLEOfIsCMField.lean#L206-L235

import Mathlib
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_d3.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsStarNormLEOfIsCMField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField
open GlobalTheory
open StarNormBound

theorem GlobalTheory.exists_starNormLE_of_isCMField : ∀ (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E]
    [StarRing (NumberField.RingOfIntegers E)],
    (∀ a : NumberField.RingOfIntegers E, ((star a : NumberField.RingOfIntegers E) : E) =
      NumberField.IsCMField.complexConj E (a : E)) →
    ∀ a : NumberField.RingOfIntegers E, ∃ c : ℕ, GlobalTheory.StarNormLE a c := by sorry
