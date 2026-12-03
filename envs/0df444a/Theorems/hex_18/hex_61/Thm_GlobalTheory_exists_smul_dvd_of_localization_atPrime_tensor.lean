-- Prove2me | Theorems.hex_18.hex_61.Thm_GlobalTheory_exists_smul_dvd_of_localization_atPrime_tensor
-- name    : GlobalTheory.exists_smul_dvd_of_localization_atPrime_tensor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T23:58:16.115199+00:00
-- url     : https://prove2.me/theorems/1861f6a8-f220-5338-a6c9-cae41f37200d
-- title:
--   Global Theory: exists smul dvd of localization at Prime tensor
-- statement:
--   The Global Theory construction uses the exists smul dvd of localization at Prime tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmulDvdOfLocalizationAtPrimeTensor.lean#L9-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmulDvdOfLocalizationAtPrimeTensor.lean#L9-L33

import Mathlib
import Definitions.hex_31.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFreeOver
import Definitions.hex_ca.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GalMapGalElt
import Definitions.hex_94.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulDvdOfLocalizationAtPrimeTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open TensorProduct
open GlobalTheory

theorem GlobalTheory.exists_smul_dvd_of_localization_atPrime_tensor :
    ∀ (R C O : Type) [CommRing R] [CommRing C] [Algebra R C] [CommRing O] [Algebra R O]
    (Q : Ideal O) [Q.IsPrime] (b : R) (m : O ⊗[R] C),
    (∃ m' : Localization.AtPrime Q ⊗[R] C,
      (IsScalarTower.toAlgHom R O (Localization.AtPrime Q)).toLinearMap.rTensor C m = algebraMap R (Localization.AtPrime Q) b • m') →
    ∃ s ∉ Q, ∃ m' : O ⊗[R] C, s • m = algebraMap R O b • m' := by sorry
