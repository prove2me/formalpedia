-- Prove2me | solution 1 for GlobalTheory.ReducedInvolutionNormClass.crt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:47:32.480866+00:00
-- url     : https://prove2.me/submissions/c7b87d73-530f-44ef-a6ea-2cfbb9698e82

import Mathlib
import Definitions.hex_6e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormClassFiniteOfReducedRatAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Classical
open GlobalTheory
open GlobalTheory.ReducedInvolutionNormClass
variable {E : Type} [CommRing E] [Algebra ℚ E] [FiniteDimensional ℚ E]
variable [IsReduced E]
namespace GlobalTheory.ReducedInvolutionNormClass
theorem _root_.solution (c : MaximalSpectrum E → E) : ∃ u : E, ∀ I : MaximalSpectrum E, u - c I ∈ I.asIdeal := by
  haveI : IsArtinianRing E := IsArtinianRing.of_finite ℚ E
  refine ⟨(IsArtinianRing.equivPi E).symm (fun I => Ideal.Quotient.mk I.asIdeal (c I)), fun I => ?_⟩
  rw [← Ideal.Quotient.eq]
  exact congrFun ((IsArtinianRing.equivPi E).apply_symm_apply
    (fun I => Ideal.Quotient.mk I.asIdeal (c I))) I
end GlobalTheory.ReducedInvolutionNormClass
