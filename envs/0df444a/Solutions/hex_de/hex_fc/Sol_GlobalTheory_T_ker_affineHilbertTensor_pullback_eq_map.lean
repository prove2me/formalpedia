-- Prove2me | solution 1 for GlobalTheory.T.ker_affineHilbertTensor_pullback_eq_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:37:05.173401+00:00
-- url     : https://prove2.me/submissions/f150950d-cb78-4b20-9fec-a9ff77410639

import Mathlib
import Definitions.hex_80.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerAffineHilbertTensorPullbackEqMap
import Mathlib
import Definitions.hex_56.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfSecAlgTop
import Definitions.hex_b6.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerAffineHilbertTensorPullbackEqMapStatement
import Theorems.hex_ad.hex_8c.Thm_GlobalTheory_HilbAff_ker_kappa_xI_comap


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A B C : Type) [CommRing A] [CommRing B] [Algebra A B] [CommRing C] [Algebra A C] (J : Ideal (C ⊗[A] B)) (Z : Scheme.{0}) (h : Z ⟶ Spec (CommRingCat.of C)) (U : Z.affineOpens), letI := (GlobalTheory.HilbAff.secAlg A (h ≫ Spec.map (CommRingCat.ofHom (algebraMap A C))) U).toAlgebra; ∃ φ : C →ₐ[A] Γ(Z, U), φ.toRingHom = GlobalTheory.HilbAff.secAlg C h U ∧ RingHom.ker (GlobalTheory.HilbAff.kappa A B (h ≫ Spec.map (CommRingCat.ofHom (algebraMap A C))) ((GlobalTheory.HilbAff.xI A B C J).comap (GlobalTheory.HilbAff.bc A B (Spec.map (CommRingCat.ofHom (algebraMap A C))) h)) U) = J.map (Algebra.TensorProduct.map φ (AlgHom.id A B)) := by
  first | (exact @GlobalTheory.HilbAff.ker_kappa_xI_comap) | (exact GlobalTheory.HilbAff.ker_kappa_xI_comap) | (intros; apply GlobalTheory.HilbAff.ker_kappa_xI_comap <;> assumption)
end _root_.GlobalTheory.T
