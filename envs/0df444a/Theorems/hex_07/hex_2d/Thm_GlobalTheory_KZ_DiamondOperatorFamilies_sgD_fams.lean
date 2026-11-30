-- Prove2me | Theorems.hex_07.hex_2d.Thm_GlobalTheory_KZ_DiamondOperatorFamilies_sgD_fams
-- name    : GlobalTheory.KZ.DiamondOperatorFamilies.sgD_fams
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:08:59.872939+00:00
-- url     : https://prove2.me/theorems/072dbc91-8d50-5ee4-9795-36cf0799d050
-- title:
--   Diamond Operator Families: sg D fams
-- statement:
--   The Diamond Operator Families construction uses the sg D fams property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ChosenDiamondMatrixLetterOperatorsCosetSums.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ChosenDiamondMatrixLetterOperatorsCosetSums.lean#L23-L30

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

theorem GlobalTheory.KZ.DiamondOperatorFamilies.sgD_fams : ∀ (N l : ℕ), 0 < N → l.Prime → ¬ l ∣ N → (∀ d : ℕ, Nat.Coprime d N → GlobalTheory.HeckeFamilyMatrices.IsDiam N l (d : ZMod N) (sgD N l d)) ∧ (∀ q : ℕ, opL ℂ N l (Letter.T q) = ∑ i, opP ℂ (GlobalTheory.HeckeFamilyMatrices.tqFam q (sgD N l q) i)) ∧ opL ℂ N l Letter.U = ∑ i, opP ℂ (GlobalTheory.HeckeFamilyMatrices.ulFam l i) ∧ ∀ d : ℕ, opL ℂ N l (Letter.D d) = ∑ _i : Unit, opP ℂ (GlobalTheory.HeckeFamilyMatrices.mat (sgD N l d)) := by sorry
