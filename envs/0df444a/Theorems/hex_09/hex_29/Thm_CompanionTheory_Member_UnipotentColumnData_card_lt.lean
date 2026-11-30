-- Prove2me | Theorems.hex_09.hex_29.Thm_CompanionTheory_Member_UnipotentColumnData_card_lt
-- name    : CompanionTheory.Member.UnipotentColumnData.card_lt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T18:06:20.479579+00:00
-- url     : https://prove2.me/theorems/0929bb5b-1b9f-5242-baa8-ebd90d5c73e3
-- title:
--   Unipotent Column Data: card lt
-- statement:
--   The Unipotent Column Data construction uses the card lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WhittakerJacquetIdempotentsPropertiesPrimeField.lean#L207-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WhittakerJacquetIdempotentsPropertiesPrimeField.lean#L207-L220

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_12.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerJacquetIdempotentsPropertiesPrimeField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open CompanionTheory CompanionTheory.Member CompanionTheory.Member.UnipotentColumnData
variable {g : ℕ} [Fact g.Prime]

theorem CompanionTheory.Member.UnipotentColumnData.card_lt (N : ℕ) :
    (Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2).card = N * (N - 1) / 2 := by sorry
