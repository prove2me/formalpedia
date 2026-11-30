-- Prove2me | Theorems.hex_23.hex_b5.Thm_GlobalTheory_KZ_DiamondOperatorFamilies_isDiamondMatrixAtLevel_of_gamma1Gamma0
-- name    : GlobalTheory.KZ.DiamondOperatorFamilies.isDiamondMatrixAtLevel_of_gamma1Gamma0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:11:24.035126+00:00
-- url     : https://prove2.me/theorems/23b573a0-d3f1-4af7-9278-e8a93b8c00b4
-- title:
--   Diamond Operator Families: is Diamond Matrix At Level of gamma1 Gamma0
-- statement:
--   The Diamond Operator Families construction uses the is Diamond Matrix At Level of gamma1 Gamma0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ChosenDiamondMatrixLetterOperatorsCosetSums.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ChosenDiamondMatrixLetterOperatorsCosetSums.lean#L10-L21

import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_17.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ChosenDiamondMatrixLetterOperatorsCosetSums
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.DiamondOperatorFamilies

theorem GlobalTheory.KZ.DiamondOperatorFamilies.isDiamondMatrixAtLevel_of_gamma1Gamma0 {N l d : ℕ} (hl : l.Prime) (hlN : ¬ l ∣ N) {γ : SL(2, ℤ)} (h : GlobalTheory.KZ.IsDiam N l d γ) :
    GlobalTheory.HeckeFamilyMatrices.IsDiam N l (d : ZMod N) γ := by sorry
