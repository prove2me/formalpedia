-- Prove2me | Theorems.hex_35.hex_5d.Thm_GlobalTheory_EisM_RankinZero_lseries_Vo
-- name    : GlobalTheory.EisM.RankinZero.lseries_Vo
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:07:22.917453+00:00
-- url     : https://prove2.me/theorems/355d0d4c-c65d-58d7-8098-38d6da9d4638
-- title:
--   Rankin Zero: lseries Vo
-- statement:
--   The Rankin Zero construction uses the lseries Vo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RankinValuesAtZero.lean#L25-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RankinValuesAtZero.lean#L25-L52

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_84.hex_3e.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_Chapter
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_b2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffHeckeVOperatorRaisesLevelStatement
import Definitions.hex_e0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFormConjugateCoefficientsInvCharStatement
import Definitions.hex_9e.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormCoeffSeqLinearStructureStatement
import Definitions.hex_68.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankinDirichletSeriesIdentityHeckeStatement
import Definitions.hex_fd.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwistedLvalueNeZeroEdgeStatement
import Definitions.hex_2b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffEisensteinSeriesTwistedHeckeUHeckeVStatement
import Definitions.hex_5e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffEisensteinSeriesTwistedQExpansionDoubleStatement
import Definitions.hex_d5.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepletedCuspEigenformHeckeRelationsStatement
import Definitions.hex_ae.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankinMeanSquareCuspFormStatement
import Definitions.hex_ad.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankinUnfoldingPeterssonEisensteinLatticeSumStatement
import Definitions.hex_62.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankinIntegralTendstoAtZeroStatement
import Definitions.hex_ac.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankinValuesAtZero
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
open GlobalTheory GlobalTheory.EisM GlobalTheory.EisM.RankinZero

theorem GlobalTheory.EisM.RankinZero.lseries_Vo (l : ℕ) (hl : 0 < l) (t : ℂ) (h b : ℕ → ℂ) (hb : ∀ n, n ≠ 0 → b (l * n) = t * b n)
    (W : ℂ) :
    LSeries (fun n => conj (Vo l h n) * b n) W = t / (l : ℂ) ^ W * LSeries (fun n => conj (h n) * b n) W := by sorry
