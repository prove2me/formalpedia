-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwaHaar.mp_restrict_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:58:07.824549+00:00
-- url     : https://prove2.me/submissions/44f63ba9-3853-4ba9-843d-79aa21f6d99a

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_60.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Th
import Definitions.hex_30.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompositionGlTwoHolds
import Definitions.hex_ea.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestVectorNonvanishingLocal
import Definitions.hex_d4.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaHaarMeasureDecomposition
import Theorems.hex_be.hex_20.Thm_GlobalTheory_CompanionTheory_LocalTestVectors_secondCountable_GL2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwaHaar
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
attribute [local instance] secondCountable_units GlobalTheory.CompanionTheory.LocalTestVectors.secondCountable_GL2
attribute [local instance] finite_restrict
attribute [local instance] haar_inst
attribute [local instance] right_inst
namespace GlobalTheory.CompanionTheory.IwaHaar
theorem _root_.solution (ψ : AddChar F Circle) {k : GL (Fin 2) F} (hk : k ∈ GLnLocal.integralGL F 2) :
    MeasurePreserving (k * ·) ((LFS.hG ψ).restrict (K2 F)) ((LFS.hG ψ).restrict (K2 F)) := by
  have h := (measurePreserving_mul_left (LFS.hG ψ) k).restrict_preimage
    (GLnLocal.isOpen_integralGL F 2).measurableSet
  have e : (k * ·) ⁻¹' ((GLnLocal.integralGL F 2 : Subgroup (GL (Fin 2) F)) : Set (GL (Fin 2) F)) =
      (GLnLocal.integralGL F 2 : Set (GL (Fin 2) F)) := by
    ext g
    exact Subgroup.mul_mem_cancel_left _ hk
  rw [e] at h
  exact h
end GlobalTheory.CompanionTheory.IwaHaar
