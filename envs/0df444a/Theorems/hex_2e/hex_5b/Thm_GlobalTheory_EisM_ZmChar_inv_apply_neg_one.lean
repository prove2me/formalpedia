-- Prove2me | Theorems.hex_2e.hex_5b.Thm_GlobalTheory_EisM_ZmChar_inv_apply_neg_one
-- name    : GlobalTheory.EisM.ZmChar.inv_apply_neg_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T17:20:17.693155+00:00
-- url     : https://prove2.me/theorems/2e5b9106-93f0-562c-9e51-b9719784c76a
-- title:
--   Zm Char: inv apply neg one
-- statement:
--   The Zm Char construction uses the inv apply neg one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MuModelProductIsModularFormCoeffSeqLocallyAlgebr.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MuModelProductIsModularFormCoeffSeqLocallyAlgebr.lean#L28-L31

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_bd.hex_b6.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ChapterMu
import Definitions.hex_03.hex_80.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_CuspidalUnitaryTwistsClaim
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_9d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinProductSeriesEqDepletedEisensteinProduStatement
import Definitions.hex_32.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinPeriodicWeightsIsModularFormStatement
import Definitions.hex_2e.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsModularFormCoeffSeqHeckeUAndDepletionStatement
import Definitions.hex_2e.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormCoeffSeqLinearStructure
import Definitions.hex_fc.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormCoeffSeqMulAndQExpansion
import Definitions.hex_99.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MuModelProductIsModularFormCoeffSeqLocallyAlgebr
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
open GlobalTheory GlobalTheory.EisM GlobalTheory.EisM.ZmChar

theorem GlobalTheory.EisM.ZmChar.inv_apply_neg_one {M : ℕ} (χ : DirichletCharacter ℂ M) : χ⁻¹ (-1) = χ (-1) := by sorry
