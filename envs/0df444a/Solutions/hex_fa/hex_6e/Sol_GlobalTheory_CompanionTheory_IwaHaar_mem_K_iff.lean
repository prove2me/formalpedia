-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwaHaar.mem_K_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:00:01.488485+00:00
-- url     : https://prove2.me/submissions/a4c1ae61-3ce8-4219-9e41-761f975e4189

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_60.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Th
import Definitions.hex_30.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompositionGlTwoHolds
import Definitions.hex_ea.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestVectorNonvanishingLocal
import Definitions.hex_d4.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaHaarMeasureDecomposition
import Theorems.hex_60.hex_6d.Thm_GlobalTheory_CompanionTheory_IwaHaar_unipotent_mem_integral_GL_iff
import Theorems.hex_a1.hex_bb.Thm_GlobalTheory_CompanionTheory_IwaHaar_hI_mem
import Theorems.hex_fc.hex_e8.Thm_GlobalTheory_CompanionTheory_LocalTestVectors_modulus_of_decomp
import Theorems.hex_be.hex_20.Thm_GlobalTheory_CompanionTheory_LocalTestVectors_secondCountable_GL2
import Theorems.hex_50.hex_3f.Thm_GlobalTheory_CompanionTheory_LocalTestVectors_unipotent_neg_mul
import Theorems.hex_55.hex_9d.Thm_GroundTheory_LocalField_modulus_mul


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
omit [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.IwaHaar
theorem _root_.solution {p : Fˣ × Fˣ × GL (Fin 2) F} (hp : p.2.2 ∈ GLnLocal.integralGL F 2) (x : F) :
    uni2 x * hI p ∈ GLnLocal.integralGL F 2 ↔
      (modulus (p.1 : F) = 1 ∧ modulus (p.2.1 : F) = 1) ∧ x ∈ 𝒪[F] := by
  constructor
  · intro h
    have e : dg2 (p.1 * p.2.1) p.2.1 * p.2.2 = uni2 (-x) * (uni2 x * hI p) := by
      rw [← mul_assoc, GlobalTheory.CompanionTheory.LocalTestVectors.unipotent_neg_mul, one_mul]
      rfl
    obtain ⟨h1, h2⟩ := GlobalTheory.CompanionTheory.LocalTestVectors.modulus_of_decomp hp h e
    rw [Units.val_mul, modulus_mul, h2, mul_one] at h1
    refine ⟨⟨h1, h2⟩, ?_⟩
    exact (unipotent_mem_integral_GL_iff x).1 ((Subgroup.mul_mem_cancel_right _ (hI_mem hp h1 h2)).1 h)
  · rintro ⟨⟨h1, h2⟩, hx⟩
    exact mul_mem ((unipotent_mem_integral_GL_iff x).2 hx) (hI_mem hp h1 h2)
end GlobalTheory.CompanionTheory.IwaHaar
