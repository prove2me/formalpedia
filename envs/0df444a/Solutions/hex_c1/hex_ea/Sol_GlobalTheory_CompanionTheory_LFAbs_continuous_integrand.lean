-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LFAbs.continuous_integrand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:35:35.315205+00:00
-- url     : https://prove2.me/submissions/d77d856f-ff5a-4f36-98c4-c4b189daeb53

import Mathlib
import Definitions.hex_5f.hex_9c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_FComb
import Definitions.hex_10.hex_91.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_GTorus
import Definitions.hex_5a.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionTranslation
import Definitions.hex_27.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDoubleIntegralIdentity
import Definitions.hex_08.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHolomorphyInParameter
import Definitions.hex_45.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalIntegrandIntegrable
import Theorems.hex_2f.hex_d5.Thm_GlobalTheory_CompanionTheory_LFHolP_cont_inn
import Theorems.hex_ab.hex_2a.Thm_GlobalTheory_CompanionTheory_LFHolP_continuous_mp_det
import Theorems.hex_e9.hex_83.Thm_GlobalTheory_CompanionTheory_RankinSelbergMellinContinuation_isLocallyConstant_of_invariant
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_ab.hex_2f.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Filter Topology
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFAbs
open Ad3 Ad3.LFS GlobalTheory.CompanionTheory.LFHolP
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.LFAbs
theorem _root_.solution {ψ : AddChar F Circle} {W' : GL (Fin 2) F → ℂ}
    {Φ : Matrix (Fin 2) (Fin 3) F → ℂ}
    (hU : ∃ U : OpenSubgroup (GL (Fin 2) F), ∀ g, ∀ u ∈ U, W' (g * u) = W' g) (hΦ : Φ ∈ SB F) :
    Continuous fun h : GL (Fin 2) F =>
      W' h⁻¹ * mp (GeneralLinearGroup.det h) (3 / 2) * inn ψ Φ h 1 := by
  obtain ⟨U, hU⟩ := hU
  have hW : Continuous W' :=
    (GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation.isLocallyConstant_of_invariant W' U.toSubgroup U.isOpen hU).continuous
  exact ((hW.comp continuous_inv).mul (continuous_mp_det _)).mul (cont_inn ψ Φ hΦ)
end GlobalTheory.CompanionTheory.LFAbs
