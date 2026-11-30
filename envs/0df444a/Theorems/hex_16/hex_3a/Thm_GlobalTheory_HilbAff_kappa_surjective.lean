-- Prove2me | Theorems.hex_16.hex_3a.Thm_GlobalTheory_HilbAff_kappa_surjective
-- name    : GlobalTheory.HilbAff.kappa_surjective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:58:52.227296+00:00
-- url     : https://prove2.me/theorems/163a70bb-7341-5d48-b82a-ff774a76f5e1
-- title:
--   Hilb Aff: kappa surjective
-- statement:
--   The Hilb Aff construction uses the kappa surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertTensorToSubschemeSectionsSurjective.lean#L8-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertTensorToSubschemeSectionsSurjective.lean#L8-L40

import Mathlib
import Definitions.hex_56.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfSecAlgTop
import Definitions.hex_e7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertTensorToSubschemeSectionsSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
open GlobalTheory GlobalTheory.HilbAff

theorem GlobalTheory.HilbAff.kappa_surjective (A B : Type) [CommRing A] [CommRing B] [Algebra A B] {T : Scheme.{0}}
    (g : T ⟶ Spec (CommRingCat.of A)) (I : (pullback (str A B) g).IdealSheafData)
    (U : T.affineOpens) : Function.Surjective (kappa A B g I U) := by sorry
