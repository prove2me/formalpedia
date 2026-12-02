-- Prove2me | Theorems.hex_10.hex_79.Thm_GlobalTheory_Dict_VacForm_eq_smul_chi
-- name    : GlobalTheory.Dict.VacForm.eq_smul_chi
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T11:19:37.826073+00:00
-- url     : https://prove2.me/theorems/1079cda7-460d-5814-a506-aa363c9baf4d
-- title:
--   Vac Form: eq smul chi
-- statement:
--   The Vac Form construction uses the eq smul chi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/PeriodCoordinateThetaOfSignedHeisenbergVacuum.lean#L167-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/PeriodCoordinateThetaOfSignedHeisenbergVacuum.lean#L167-L261

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_b3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionPreservesThetaAndInnerProduct
import Definitions.hex_e5.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaCharacteristicsIffTestFunctionThetaSeries
import Definitions.hex_12.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_EqOfSiegelThetaSeriesRationalEq
import Definitions.hex_17.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SymplecticSiegelActionMemUpperHalfSpaceAndCocycl
import Definitions.hex_98.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsWeilOfSymplectic
import Definitions.hex_5a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HeisenbergOperatorRationalPointLaws
import Definitions.hex_56.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CanonicalThetaExponentSymplecticInvariant
import Definitions.hex_f9.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PeriodCoordinateThetaOfSignedHeisenbergVacuum
import Theorems.hex_d2.hex_66.Thm_ReciprocityTheory_L2DbarEstimates_Ck_cexp
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_08.hex_80.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_cexp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex GlobalTheory GlobalTheory.SW
open scoped ComplexConjugate Real Classical
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.VacForm
variable {n g : ℕ}

theorem GlobalTheory.Dict.VacForm.eq_smul_chi (ψ : TF n g) (c₁ c₂ : Fin g → ℚ) (hc : ∀ i, c₁ i = 0 ∨ c₁ i = 1 / 2)
    (h1 : ∀ k i, cexp (2 * π * I * c₁ i) • heisS (Matrix.single k i 1) 0 ψ = ψ)
    (h2 : ∀ k i, cexp (2 * π * I * c₂ i) • heisS 0 (Matrix.single k i 1) ψ = ψ) :
    ∃ C : ℂ, ψ = C • CharLink.chi (fun _ => c₁) (fun _ => c₂) := by sorry
