-- Prove2me | solution 1 for GlobalTheory.PolynomialPushoutEquivalence.isPushout_poly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:17:38.335036+00:00
-- url     : https://prove2.me/submissions/84722e8f-8a55-40d0-ba40-a0a3a6ffb502

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPushoutPoly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open GlobalTheory GlobalTheory.PolynomialPushoutEquivalence
namespace GlobalTheory.PolynomialPushoutEquivalence
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) :
    IsPushout (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)) (CommRingCat.ofHom φ)
      (CommRingCat.ofHom (Polynomial.mapRingHom φ)) (CommRingCat.ofHom (Polynomial.C : B →+* Polynomial B)) := by

  let _ : Algebra A B := φ.toAlgebra
  let _ : Algebra (Polynomial A) (Polynomial B) := Polynomial.algebra A B
  exact CommRingCat.isPushout_of_isPushout A (Polynomial A) B (Polynomial B)
end GlobalTheory.PolynomialPushoutEquivalence
