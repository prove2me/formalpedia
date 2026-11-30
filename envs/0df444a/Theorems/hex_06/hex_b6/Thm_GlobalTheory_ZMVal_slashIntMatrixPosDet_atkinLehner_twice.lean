-- Prove2me | Theorems.hex_06.hex_b6.Thm_GlobalTheory_ZMVal_slashIntMatrixPosDet_atkinLehner_twice
-- name    : GlobalTheory.ZMVal.slashIntMatrixPosDet_atkinLehner_twice
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T17:20:36.164975+00:00
-- url     : https://prove2.me/theorems/06b66a6d-1ac4-52fe-85d5-35ac36dd0a8e
-- title:
--   ZMVal: slash Int Matrix Pos Det atkin Lehner twice
-- statement:
--   The ZMVal construction uses the slash Int Matrix Pos Det atkin Lehner twice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MuModelProductValueNeZeroOfDepleted.lean#L131-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MuModelProductValueNeZeroOfDepleted.lean#L131-L164

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_bd.hex_b6.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ChapterMu
import Definitions.hex_03.hex_80.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_CuspidalUnitaryTwistsClaim
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_9d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinProductSeriesEqDepletedEisensteinProduStatement
import Definitions.hex_94.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AtkinLehnerEisStatement
import Definitions.hex_fb.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ZsEqMulDepEis
import Definitions.hex_32.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinPeriodicWeightsIsModularFormStatement
import Definitions.hex_2e.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsModularFormCoeffSeqHeckeUAndDepletionStatement
import Definitions.hex_9a.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffEisensteinSeriesTwistedHeckeUHeckeV
import Definitions.hex_80.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffHeckeUVCauchyProductIdentities
import Definitions.hex_fc.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormCoeffSeqMulAndQExpansion
import Definitions.hex_35.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashIntMatrixPosDetProperties
import Definitions.hex_2e.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormCoeffSeqLinearStructure
import Definitions.hex_bb.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormCoeffSeqEqOfPosCoeffEq
import Definitions.hex_5f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionFunctionInjectiveOfPolynomialGrowth
import Definitions.hex_48.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DirichletCharFiniteFourierTransformProperties
import Definitions.hex_10.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MuModelProductValueNeZeroOfDepleted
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
open GlobalTheory GlobalTheory.ZMVal

theorem GlobalTheory.ZMVal.slashIntMatrixPosDet_atkinLehner_twice (j N l : ℕ) (a₀ b₀ c₀ d₀ : ℤ) (hdet : N * a₀ * d₀ - l * b₀ * c₀ = 1) (hj : 1 ≤ j) (hN : 0 < N)
    (ε : ℤ → ℂ) (f : ℍ → ℂ) (hf : Inv j (N * l) ε f) :
    ∃ d : ℤ, IsCoprime d ((N * l : ℕ) : ℤ) ∧
      slz j !![(N : ℤ) * a₀, b₀; N * l * c₀, N * d₀] (slz j !![(N : ℤ) * a₀, b₀; N * l * c₀, N * d₀] f) =
        ((N : ℂ) ^ j / (N : ℂ) ^ 2 * ε d) • f := by sorry
