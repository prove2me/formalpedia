-- Prove2me | Theorems.hex_38.hex_1e.Thm_GlobalTheory_EisM_eigF_of_prim
-- name    : GlobalTheory.EisM.eigF_of_prim
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T17:43:11.839896+00:00
-- url     : https://prove2.me/theorems/381e3ecb-cca2-5fb4-ac67-91b193157f9e
-- title:
--   Eis M: eig F of prim
-- statement:
--   The Eis M construction uses the eig F of prim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsHeckeEigenfunctionalOfDepletedEigenform.lean#L23-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsHeckeEigenfunctionalOfDepletedEigenform.lean#L23-L117

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_2c.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsModularFormCoeffSeqHeckeTOfPrimeNotDvdStatement
import Definitions.hex_b2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffHeckeVOperatorRaisesLevelStatement
import Definitions.hex_b7.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HalfPeterssonIntegralHeckeTAdjointStatement
import Definitions.hex_0c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HalfPeterssonIntegralHeckeUAdjointStatement
import Definitions.hex_e0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFormConjugateCoefficientsInvCharStatement
import Definitions.hex_2e.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsModularFormCoeffSeqHeckeUAndDepletionStatement
import Definitions.hex_19.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffHeckeUVCauchyProductIdentitiesStatement
import Definitions.hex_7a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LinearFunctionalEqCoeffLinearCombinationFiniteStatement
import Definitions.hex_9e.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormCoeffSeqLinearStructureStatement
import Definitions.hex_a3.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HalfPeterssonIntegralWeightedLinearFormsStatement
import Definitions.hex_67.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSturmBoundIsModularFormCoeffSeqStatement
import Definitions.hex_10.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumSlashHeckeRepLowerLevelEqPowMulHeckeVStatement
import Definitions.hex_b9.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumSlashHeckeRepLowerHeckeVEigenformStatement
import Definitions.hex_c9.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHeckeEigenfunctionalOfDepletedEigenform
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
open GlobalTheory GlobalTheory.EisM

theorem GlobalTheory.EisM.eigF_of_prim : ∀ (k N l : ℕ) (χ : DirichletCharacter ℂ N) (g : ℕ → ℂ) (ρ : ℍ → ℝ) (α β : ℂ), 1 ≤ k → 0 < N → l.Prime → ¬ l ∣ N → Prim k N χ g → Wt (N * l) ρ → α + β = χ⁻¹ l * g l → α * β = χ⁻¹ l * (l : ℂ) ^ (k - 1) → ∃ (B : ℕ) (c : ℕ → ℂ), EigF k N l χ⁻¹ (fun q => χ⁻¹ q * g q) α B c ∧ ∀ a, MF k (N * l) (ch χ⁻¹) a → lam B c a = pet k ρ (qs (Vo l fun n => conj (g n))) (qs a) - β / (l : ℂ) ^ k * pet k ρ (qs fun n => conj (g n)) (qs a) := by sorry
