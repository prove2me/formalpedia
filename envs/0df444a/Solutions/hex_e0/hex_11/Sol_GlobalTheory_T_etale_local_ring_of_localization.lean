-- Prove2me | solution 1 for GlobalTheory.T.etale_local_ring_of_localization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:14:31.418297+00:00
-- url     : https://prove2.me/submissions/4c596f3e-c93b-477f-916b-8bc01e10ccae

import Mathlib
import Definitions.hex_87.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalRingOfLocalization
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalRingOfLocalizationStatement
import Theorems.hex_0c.hex_b1.Thm_GlobalTheory_essEtale_atPrime_of_etale_over_atPrime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R A E : Type) [CommRing R] [CommRing A] [CommRing E] [Algebra R A] [Algebra.Etale R A] (q : Ideal A) [q.IsPrime] [Algebra (Localization.AtPrime q) E] [Algebra.Etale (Localization.AtPrime q) E] [Algebra R E] [IsScalarTower R (Localization.AtPrime q) E] (P : Ideal E) [P.IsPrime], (∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (_ : Algebra.Etale R A) (q : Ideal A) (_ : q.IsPrime), Nonempty (Localization.AtPrime q ≃ₐ[R] Localization.AtPrime P)) := by
  first | exact @GlobalTheory.essEtale_atPrime_of_etale_over_atPrime | exact GlobalTheory.essEtale_atPrime_of_etale_over_atPrime | (intros; apply GlobalTheory.essEtale_atPrime_of_etale_over_atPrime <;> assumption)
end _root_.GlobalTheory.T
