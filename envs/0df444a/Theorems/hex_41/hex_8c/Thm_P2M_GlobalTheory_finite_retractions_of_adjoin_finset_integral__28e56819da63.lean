-- Prove2me | Theorems.hex_41.hex_8c.Thm_P2M_GlobalTheory_finite_retractions_of_adjoin_finset_integral__28e56819da63
-- name    : P2M_GlobalTheory_finite_retractions_of_adjoin_finset_integral__28e56819da63
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:41:20.329946+00:00
-- url     : https://prove2.me/theorems/418c56ce-a62e-5220-b2f7-c044dde7f0d5
-- title:
--   P2 M Global Theory finite retractions of adjoin finset integral  28e56819da63: P2 M Global Theory finite retractions of adjoin finset integral  28e56819da63
-- statement:
--   The P2 M Global Theory finite retractions of adjoin finset integral  28e56819da63 construction uses the P2 M Global Theory finite retractions of adjoin finset integral  28e56819da63 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteRetractionsOfAdjoinFinsetIntegralDomain.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteRetractionsOfAdjoinFinsetIntegralDomain.lean#L36-L41

import Mathlib
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HInv
import Definitions.hex_95.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLtTopOfEssFiniteType
import Definitions.hex_d9.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRetractionsOfAdjoinFinsetIntegralDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped TensorProduct
open GlobalTheory

theorem P2M_GlobalTheory_finite_retractions_of_adjoin_finset_integral__28e56819da63 :
    ∀ (D T E : Type) [CommRing D] [IsDomain D] [CommRing T] [IsDomain T] [Algebra D T]
      [CommRing E] [Algebra D E] [Algebra.IsIntegral D E] (ι : T →ₐ[D] E) (F : Finset E),
      Algebra.adjoin D (Set.range ι ∪ (F : Set E)) = ⊤ →
        {χ : E →ₐ[D] T | χ.comp ι = AlgHom.id D T}.Finite := by sorry

alias «GlobalTheory».«finite_retractions_of_adjoin_finset_integral'» := P2M_GlobalTheory_finite_retractions_of_adjoin_finset_integral__28e56819da63
