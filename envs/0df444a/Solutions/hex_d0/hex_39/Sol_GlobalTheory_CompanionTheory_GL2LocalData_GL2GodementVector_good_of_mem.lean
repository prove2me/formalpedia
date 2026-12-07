-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2LocalData.GL2GodementVector.good_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:11:03.879432+00:00
-- url     : https://prove2.me/submissions/c98bc02b-1225-4078-be5f-064c090923f0

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
import Definitions.hex_eb.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerAdditiveCharacterEquivariance
import Definitions.hex_6a.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerCentralCharacter
import Definitions.hex_72.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSmoothness
import Definitions.hex_54.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGaugeBound
import Definitions.hex_4f.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementVectorDecayBound
import Theorems.hex_60.hex_9a.Thm_GlobalTheory_CompanionTheory_GL2LocalData_GL2GodementVector_good_zero
import Theorems.hex_c4.hex_df.Thm_GlobalTheory_CompanionTheory_GL2LocalData_GL2GodementVector_good_add
import Theorems.hex_d5.hex_67.Thm_GlobalTheory_CompanionTheory_GL2LocalData_GL2GodementVector_good_smul
import Theorems.hex_b6.hex_91.Thm_GlobalTheory_CompanionTheory_GL2LocalData_GL2GodementVector_godement_whittaker_vector_good

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.GL2Unfolding GlobalTheory.CompanionTheory.GJTwo
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2LocalData GlobalTheory.CompanionTheory.GL2LocalData.GL2GodementVector
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.GL2LocalData.GL2GodementVector
theorem _root_.solution {ψ : AddChar F Circle} (hψ : IsStd ψ) {ν : Fˣ →* ℂˣ} (hν : IsUnit1 ν)
    {W₀ : GL (Fin 2) F → ℂ} (hW : W₀ ∈ V2 ψ ν ν⁻¹) : Good ψ W₀ := by
  refine Submodule.span_induction ?_ (good_zero ψ) (fun _ _ _ _ h h' => good_add h h')
    (fun c _ _ h => good_smul c h) hW
  rintro _ ⟨φ, hφ, rfl⟩
  exact godement_whittaker_vector_good hψ hν hφ
end GlobalTheory.CompanionTheory.GL2LocalData.GL2GodementVector
