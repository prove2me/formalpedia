-- Prove2me | Theorems.hex_0b.hex_3d.Thm_GlobalTheory_GLq_GenericConstituent_isChar_of_isIrr
-- name    : GlobalTheory.GLq.GenericConstituent.isChar_of_isIrr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:41:00.53565+00:00
-- url     : https://prove2.me/theorems/0b3d1392-c4e5-5215-90e3-08eace4d8c99
-- title:
--   Generic Constituent: is Char of is Irr
-- statement:
--   The Generic Constituent construction uses the is Char of is Irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGenericConstituentHarishChandraCuspidal.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGenericConstituentHarishChandraCuspidal.lean#L63-L65

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_13.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenRegularCharacters_7e37b0d3a96055e0
import Definitions.hex_f5.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterDecompositionAndClassFunctionExpansion
import Definitions.hex_a0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraProductListIsCharacterAndPermInvari
import Definitions.hex_c6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerDimensionHarishChandraInductionMul
import Definitions.hex_e6.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentOfIrrCharacterOrthogonalCentral
import Definitions.hex_ce.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BernsteinZelevinskyDerivativeHarishChandraProduct
import Definitions.hex_d6.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerDimensionPosOfCuspidalCharacterStatement
import Definitions.hex_13.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGenericConstituentHarishChandraCuspidal
import Theorems.hex_74.hex_b8.Thm_GlobalTheory_CharDec_isChar_of_isIrr
import Theorems.hex_1d.hex_db.Thm_GlobalTheory_GLq_Leibniz_isChar_of_isIrr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.GLq GlobalTheory.Published Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.GenericConstituent
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLq.GenericConstituent.isChar_of_isIrr {G : Type} [Group G] {χ : G → ℂ} (h : IsIrr χ) : IsChar χ := by sorry
