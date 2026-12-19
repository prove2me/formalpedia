-- Prove2me | Theorems.hex_24.hex_3d.Thm_GlobalTheory_CayleyHamiltonSmallCoefficients_exists_pow_norm_lt
-- name    : GlobalTheory.CayleyHamiltonSmallCoefficients.exists_pow_norm_lt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T16:25:40.585679+00:00
-- url     : https://prove2.me/theorems/243d1620-a23c-598e-b42c-6c810ed1b1ab
-- title:
--   Cayley Hamilton Small Coefficients: exists pow norm lt
-- statement:
--   The Cayley Hamilton Small Coefficients construction uses the exists pow norm lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CayleyHamiltonHeckeEigenvectorEveryGaloisElement.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CayleyHamiltonHeckeEigenvectorEveryGaloisElement.lean#L17-L24

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_0a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalBMemKummerInvariantSet
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Definitions.hex_9c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommGaloisActionModularTowerStatement
import Definitions.hex_ae.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KmapSubMemOfASet
import Definitions.hex_5c.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerShimuraFrobeniusQuadraticModPrimePowStatement
import Definitions.hex_0f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerBettiModuleFreeFinite
import Definitions.hex_84.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFixingMulFrobAt
import Definitions.hex_d7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisRelationOfFrobApprox
import Definitions.hex_58.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalMulApply
import Definitions.hex_70.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CayleyHamiltonHeckeEigenvectorEveryGaloisElement
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.CayleyHamiltonSmallCoefficients

theorem GlobalTheory.CayleyHamiltonSmallCoefficients.exists_pow_norm_lt (l : ℕ) [Fact l.Prime] {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, ∀ a ∈ (idl l) ^ k, ‖a‖ < δ := by sorry
