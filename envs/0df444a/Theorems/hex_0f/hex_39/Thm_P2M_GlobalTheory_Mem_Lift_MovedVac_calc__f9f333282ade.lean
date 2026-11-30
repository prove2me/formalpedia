-- Prove2me | Theorems.hex_0f.hex_39.Thm_P2M_GlobalTheory_Mem_Lift_MovedVac_calc__f9f333282ade
-- name    : P2M_GlobalTheory_Mem_Lift_MovedVac_calc__f9f333282ade
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T09:19:33.194199+00:00
-- url     : https://prove2.me/theorems/0f39e384-e1ea-4c20-a97b-596c784fc594
-- title:
--   P2 M Global Theory Mem Lift Moved Vac calc  f9f333282ade: P2 M Global Theory Mem Lift Moved Vac calc  f9f333282ade
-- statement:
--   The P2 M Global Theory Mem Lift Moved Vac calc  f9f333282ade construction uses the P2 M Global Theory Mem Lift Moved Vac calc  f9f333282ade property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MovedVacuumDeriv.lean#L39-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MovedVacuumDeriv.lean#L39-L44

import Mathlib
import Definitions.hex_47.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsQuadOfPlane
import Definitions.hex_89.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionUnitaryGroupHermitian
import Definitions.hex_37.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergSmoothOfWeakDerivativeClosedSet
import Definitions.hex_c8.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionOfGaussianPairings
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_45.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeisenbergSmoothVectorDerivativeCalculus
import Definitions.hex_de.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtLineDH
import Definitions.hex_31.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FderivCompress
import Definitions.hex_6b.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FderivEqQuadComm
import Definitions.hex_34.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MovedVacuumDeriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Matrix GlobalTheory.RealWeil GlobalTheory.Mem.Lift
open scoped RealInnerProductSpace ContDiff Real ComplexOrder Topology
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Lift GlobalTheory.Mem.Lift.MovedVac
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] {J : V ≃ₗᵢ[ℝ] V}
  {ρ : V → B →L[ℂ] B}
set_option linter.unusedSectionVars false

theorem P2M_GlobalTheory_Mem_Lift_MovedVac_calc__f9f333282ade (hJ : ∀ x, J (J x) = -x) (h : IsHeis (omJ J) ρ) {f : B} (hf : Sm ρ f) :
    (∀ v, Sm ρ (dH ρ v f)) ∧ (∀ w, Sm ρ (ρ w f)) ∧
    (∀ w y, fderiv ℝ (fun u => ρ u f) w y = ρ w (dH ρ y f) - (π * I * (omJ J w y : ℂ)) • ρ w f) ∧
    (∀ v w, dH ρ v (ρ w f) = ρ w (dH ρ v f) + (2 * π * I * (omJ J v w : ℂ)) • ρ w f) := by sorry

alias «GlobalTheory».«Mem».«Lift».«MovedVac».«calc'» := P2M_GlobalTheory_Mem_Lift_MovedVac_calc__f9f333282ade
