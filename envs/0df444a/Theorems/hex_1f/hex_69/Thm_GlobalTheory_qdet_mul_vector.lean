-- Prove2me | Theorems.hex_1f.hex_69.Thm_GlobalTheory_qdet_mul_vector
-- name    : GlobalTheory.qdet_mul_vector
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T07:58:00.339525+00:00
-- url     : https://prove2.me/theorems/1f69cb44-ea84-50b7-859c-f92de6cd8700
-- title:
--   Global Theory: qdet mul vector
-- statement:
--   The Global Theory construction uses the qdet mul vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CapelliDetMulVectorType.lean#L10-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CapelliDetMulVectorType.lean#L10-L36

import Mathlib
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_b4.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliLeftComatrixStatement
import Definitions.hex_80.hex_46.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QminorCommOfCommColumnsStatement
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliDetMulVectorType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Finset
open GlobalTheory

theorem GlobalTheory.qdet_mul_vector (A : Type) [Ring A] [Algebra ℂ A] (m : ℕ)
    (E : Fin (m + 1) → Fin (m + 1) → A) (x : Fin (m + 1) → A) (hE : GlRel E)
    (hx : ∀ a b j, E a b * x j = x j * E a b + if b = j then x a else 0)
    (u : ℂ) (j : Fin (m + 1)) :
    qdet E u * x j = x j * qdet E u + ∑ a : Fin (m + 1), ((-1 : ℂ) ^ ((a : ℕ) + (j : ℕ))) •
      (x a * qminor E (Fin.succAbove a) (Fin.succAbove j) (u - 1)) := by sorry
