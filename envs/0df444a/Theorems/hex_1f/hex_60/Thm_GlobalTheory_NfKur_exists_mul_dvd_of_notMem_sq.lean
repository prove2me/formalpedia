-- Prove2me | Theorems.hex_1f.hex_60.Thm_GlobalTheory_NfKur_exists_mul_dvd_of_notMem_sq
-- name    : GlobalTheory.NfKur.exists_mul_dvd_of_notMem_sq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:49:28.196247+00:00
-- url     : https://prove2.me/theorems/1f605a0b-f414-477d-be6c-4317f6db3582
-- title:
--   Nf Kur: exists mul dvd of not Mem sq
-- statement:
--   The Nf Kur construction uses the exists mul dvd of not Mem sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnramifiedEmbeddingValues.lean#L71-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnramifiedEmbeddingValues.lean#L71-L85

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_50.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedSubfieldCriterionStatement
import Definitions.hex_9f.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedEmbeddingValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM NumberField
noncomputable section
open GlobalTheory GlobalTheory.NfKur
variable {M : Type} [Field M] [NumberField M] {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.NfKur.exists_mul_dvd_of_notMem_sq {R : Type} [CommRing R] [IsDedekindDomain R] (P : Ideal R) (a : R)
    (ha : a ∈ P) (hP : a ∉ P ^ 2) : ∃ s : R, s ∉ P ∧ ∀ b ∈ P, a ∣ s * b := by sorry
