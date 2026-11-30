-- Prove2me | solution 1 for GlobalTheory.ChowHt.Associativity.localLength_eq_colon_add_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:43:29.282179+00:00
-- url     : https://prove2.me/submissions/282009e2-e270-4c91-9a54-ae62466c6e6b

import Mathlib
import Definitions.hex_bb.hex_20.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsMultiHomogeneousFixFirstBlock_b3ed944b577456bc
import Definitions.hex_c3.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertDegreeEqSumOverComponents
import Theorems.hex_29.hex_21.Thm_GlobalTheory_ChowHt_Associativity_length_quotient_eq_sup_add_colon
import Theorems.hex_34.hex_f5.Thm_GlobalTheory_ChowHt_Associativity_map_colon_singleton

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPolynomial GlobalTheory.ChowHt
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.ChowHt.Associativity
variable {R : Type} [CommRing R]
namespace GlobalTheory.ChowHt.Associativity
theorem _root_.solution (I Q : Ideal R) [Q.IsPrime] (f : R) :
    localLength I Q = localLength (Submodule.colon I {f}) Q +
      localLength (I ⊔ Ideal.span {f}) Q := by
  have h := length_quotient_eq_sup_add_colon
    (I.map (algebraMap R (Localization.AtPrime Q))) (algebraMap R (Localization.AtPrime Q) f)
  rw [← map_colon_singleton Q.primeCompl] at h
  have e : (I ⊔ Ideal.span {f}).map (algebraMap R (Localization.AtPrime Q)) =
      I.map (algebraMap R (Localization.AtPrime Q)) ⊔
        Ideal.span {algebraMap R (Localization.AtPrime Q) f} := by
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
  rw [← e] at h
  exact h
end GlobalTheory.ChowHt.Associativity
