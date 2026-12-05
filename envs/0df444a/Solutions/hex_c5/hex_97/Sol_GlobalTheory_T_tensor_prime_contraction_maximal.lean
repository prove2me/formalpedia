-- Prove2me | solution 1 for GlobalTheory.T.tensor_prime_contraction_maximal
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:49:48.038548+00:00
-- url     : https://prove2.me/submissions/a9da9fb7-6d9b-485e-9cd3-82826b6a3bc5

import Mathlib
import Definitions.hex_06.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorPrimeContractionMaximal
import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_26.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorPrimeContractionMaximalStatement
import Theorems.hex_2d.hex_42.Thm_GlobalTheory_BaseChangeLoc_localization_atPrime_tensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal TensorProduct
set_option maxHeartbeats 1000000
theorem solution : ∀ (A C R : Type) [CommRing A] [CommRing C] [CommRing R] [Algebra A C] [Algebra A R] (Q : Ideal (C ⊗[A] R)) [Q.IsPrime], ∃ (Q' : Ideal (Localization.AtPrime (Q.comap (Algebra.TensorProduct.includeLeft : C →ₐ[A] C ⊗[A] R)) ⊗[A] R)) (_ : Q'.IsPrime), Q'.comap (Algebra.TensorProduct.includeLeft : Localization.AtPrime (Q.comap (Algebra.TensorProduct.includeLeft : C →ₐ[A] C ⊗[A] R)) →ₐ[A] _ ⊗[A] R) = maximalIdeal _ ∧ (IsDomain (Localization.AtPrime Q') → IsIntegrallyClosed (Localization.AtPrime Q') → IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q)) := by
  first | exact @GlobalTheory.BaseChangeLoc.localization_atPrime_tensor | exact GlobalTheory.BaseChangeLoc.localization_atPrime_tensor | (intros; apply GlobalTheory.BaseChangeLoc.localization_atPrime_tensor <;> assumption)
