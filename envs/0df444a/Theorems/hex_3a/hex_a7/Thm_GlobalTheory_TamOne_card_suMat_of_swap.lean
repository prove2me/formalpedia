-- Prove2me | Theorems.hex_3a.hex_a7.Thm_GlobalTheory_TamOne_card_suMat_of_swap
-- name    : GlobalTheory.TamOne.card_suMat_of_swap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:00:33.390335+00:00
-- url     : https://prove2.me/theorems/3aa7b73a-1fb2-560f-a82a-d2182a921c2c
-- title:
--   Tam One: card su Mat of swap
-- statement:
--   The Tam One construction uses the card su Mat of swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardSpecialUnitarySplitEqSL.lean#L11-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardSpecialUnitarySplitEqSL.lean#L11-L68

import Mathlib
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_56.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardSpecialUnitarySplitEqSL
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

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

theorem GlobalTheory.TamOne.card_suMat_of_swap {A B : Type} [CommRing A] [CommRing B] (c : A →+* A) (e : A ≃+* B × B)
    (he : ∀ x, e (c x) = (e x).swap) (r : ℕ) :
    Nat.card (suMat A c r) = Nat.card (Matrix.SpecialLinearGroup (Fin r) B) := by sorry
