-- Prove2me | Theorems.hex_3e.hex_74.Thm_GlobalTheory_DepletedValue_char_eq
-- name    : GlobalTheory.DepletedValue.char_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T17:18:34.282273+00:00
-- url     : https://prove2.me/theorems/3e74edad-4f5c-54cd-96ea-5ca7a4b1c2db
-- title:
--   Depleted Value: char eq
-- statement:
--   The Depleted Value construction uses the char eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DepletedEisensteinProductValueNeZeroOfRankin.lean#L116-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DepletedEisensteinProductValueNeZeroOfRankin.lean#L116-L123

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_84.hex_3e.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_Chapter
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_b2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffHeckeVOperatorRaisesLevelStatement
import Definitions.hex_6b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormCoeffSeqEqOfPosCoeffEqStatement
import Definitions.hex_2e.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsModularFormCoeffSeqHeckeUAndDepletionStatement
import Definitions.hex_32.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinPeriodicWeightsIsModularFormStatement
import Definitions.hex_2b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffEisensteinSeriesTwistedHeckeUHeckeVStatement
import Definitions.hex_19.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffHeckeUVCauchyProductIdentitiesStatement
import Definitions.hex_68.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DirichletCharFiniteFourierTransformPropertiesStatement
import Definitions.hex_9e.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormCoeffSeqLinearStructureStatement
import Definitions.hex_17.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormCoeffSeqMulAndQExpansionStatement
import Definitions.hex_f8.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ZsEqMulDepEisStatement
import Definitions.hex_aa.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepletedEisensteinProductValueNeZeroOfRankin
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
open GlobalTheory GlobalTheory.DepletedValue

theorem GlobalTheory.DepletedValue.char_eq {N l : ℕ} (χ θ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ l) (φ : DirichletCharacter ℂ (N * l))
    (hφ : ∀ d : ℤ, ch φ d = ch (θ * χ) d * ch ψ d) (d : ℤ) (hd : IsCoprime d ((N * l : ℕ) : ℤ)) :
    ch ψ d * ch θ d * ch φ⁻¹ d = ch χ⁻¹ d := by sorry
