-- Prove2me | Theorems.hex_2b.hex_35.Thm_P2M_GlobalTheory_EisM_AtkinLehner_alConjInv_mul__276ac16a89a6
-- name    : P2M_GlobalTheory_EisM_AtkinLehner_alConjInv_mul__276ac16a89a6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:39:04.957353+00:00
-- url     : https://prove2.me/theorems/2b352264-52de-5a0f-9546-2f46875f2e2d
-- title:
--   P2 M Global Theory Eis M Atkin Lehner al Conj Inv mul  276ac16a89a6: P2 M Global Theory Eis M Atkin Lehner al Conj Inv mul  276ac16a89a6
-- statement:
--   The P2 M Global Theory Eis M Atkin Lehner al Conj Inv mul  276ac16a89a6 construction uses the P2 M Global Theory Eis M Atkin Lehner al Conj Inv mul  276ac16a89a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AtkinLehnerIntertwinesHeckeOperators.lean#L141-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AtkinLehnerIntertwinesHeckeOperators.lean#L141-L150

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_bd.hex_b6.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ChapterMu
import Definitions.hex_03.hex_80.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_CuspidalUnitaryTwistsClaim
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_bb.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionHeckeUEqSumSlash
import Definitions.hex_2d.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffHeckeTOperatorQExpansionSlashSum
import Definitions.hex_35.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashIntMatrixPosDetProperties
import Definitions.hex_a8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharacterSlashSumIndepReps
import Definitions.hex_7f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftGamma0CosetDecompositionHeckeRepTOperator
import Definitions.hex_74.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeULeftRepresentativesLevelChange
import Definitions.hex_03.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AtkinLehnerIntertwinesHeckeOperators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
noncomputable section
open GlobalTheory GlobalTheory.EisM GlobalTheory.EisM.AtkinLehner
variable {N l : ℕ} {a b c d : ℤ}

theorem P2M_GlobalTheory_EisM_AtkinLehner_alConjInv_mul__276ac16a89a6 (h : (N : ℤ) * a * d - l * b * c = 1) (hN : 0 < N) (hl : 0 < l) (A B : M2)
    (hA : ((N * l : ℕ) : ℤ) ∣ A 1 0) (hB : ((N * l : ℕ) : ℤ) ∣ B 1 0) :
    alConjInv N l a b c d (A * B) = alConjInv N l a b c d A * alConjInv N l a b c d B := by sorry

alias «GlobalTheory».«EisM».«AtkinLehner».«alConjInv_mul'» := P2M_GlobalTheory_EisM_AtkinLehner_alConjInv_mul__276ac16a89a6
