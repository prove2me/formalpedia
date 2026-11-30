-- Prove2me | solution 1 for GlobalTheory.FinRedTensor.formallyUnramified_int_of_finite_isReduced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:27:09.986831+00:00
-- url     : https://prove2.me/submissions/216efc4f-0518-4962-9e2a-3b50b61e33e0

import Mathlib
import Definitions.hex_e4.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsReducedFieldTensorIntFiniteReduced
import Theorems.hex_a7.hex_52.Thm_GlobalTheory_FinRedTensor_formallyUnramified_int_of_finite_field

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.FinRedTensor
namespace GlobalTheory.FinRedTensor
theorem _root_.solution (A : Type) [CommRing A] [Finite A]
    [IsReduced A] : Algebra.FormallyUnramified ℤ A := by
  haveI : IsArtinianRing A := inferInstance
  have h : Algebra.FormallyUnramified ℤ (∀ I : MaximalSpectrum A, A ⧸ I.asIdeal) := by
    rw [Algebra.FormallyUnramified.pi_iff]
    intro I
    have := I.isMaximal
    letI := Ideal.Quotient.field I.asIdeal
    haveI : Finite (A ⧸ I.asIdeal) :=
      Finite.of_surjective (Ideal.Quotient.mk I.asIdeal) Ideal.Quotient.mk_surjective
    exact formallyUnramified_int_of_finite_field _
  exact Algebra.FormallyUnramified.of_equiv ((IsArtinianRing.equivPi A).restrictScalars ℤ).symm
end GlobalTheory.FinRedTensor
