-- Prove2me | Theorems.hex_2d.hex_42.Thm_GlobalTheory_BaseChangeLoc_localization_atPrime_tensor
-- name    : GlobalTheory.BaseChangeLoc.localization_atPrime_tensor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:34:25.591072+00:00
-- url     : https://prove2.me/theorems/2d42d5aa-1861-59c6-a94a-1e039e82574a
-- title:
--   Base Change Loc: localization at Prime tensor
-- statement:
--   The Base Change Loc construction uses the localization at Prime tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TensorPrimeContractionMaximal.lean#L8-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TensorPrimeContractionMaximal.lean#L8-L67

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_06.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorPrimeContractionMaximal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.BaseChangeLoc

theorem GlobalTheory.BaseChangeLoc.localization_atPrime_tensor (A C R : Type) [CommRing A] [CommRing C] [CommRing R] [Algebra A C]
    [Algebra A R] (Q : Ideal (C ⊗[A] R)) [Q.IsPrime] :
    ∃ (Q' : Ideal (Localization.AtPrime (Q.comap (Algebra.TensorProduct.includeLeft : C →ₐ[A] C ⊗[A] R)) ⊗[A] R))
      (_ : Q'.IsPrime),
      Q'.comap (Algebra.TensorProduct.includeLeft :
        Localization.AtPrime (Q.comap (Algebra.TensorProduct.includeLeft : C →ₐ[A] C ⊗[A] R)) →ₐ[A] _ ⊗[A] R) =
          maximalIdeal _ ∧
      (IsDomain (Localization.AtPrime Q') → IsIntegrallyClosed (Localization.AtPrime Q') →
        IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q)) := by sorry
