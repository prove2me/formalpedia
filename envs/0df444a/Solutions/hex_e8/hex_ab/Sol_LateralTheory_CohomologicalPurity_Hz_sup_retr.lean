-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Hz.sup_retr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:45:50.055262+00:00
-- url     : https://prove2.me/submissions/2ac86918-b479-4ad2-9b8d-ffb80955830a

import Definitions.hex_32.hex_49.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCutDef
import Definitions.hex_ce.hex_96.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSupPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz
variable {A S S' : Type} [CommRing A] [CommRing S] [CommRing S'] [Algebra A S] [Algebra A S'] (I : Ideal A)
namespace LateralTheory.CohomologicalPurity.Hz
theorem _root_.solution (hr : ∃ r : S →+* A ⧸ I, r.comp (algebraMap A S) = Ideal.Quotient.mk I)
    (hr' : ∃ r : S' →+* A ⧸ I, r.comp (algebraMap A S') = Ideal.Quotient.mk I) :
    ∃ r : S ⊗[A] S' →+* A ⧸ I, r.comp (algebraMap A (S ⊗[A] S')) = Ideal.Quotient.mk I := by
  obtain ⟨r, hr⟩ := hr
  obtain ⟨r', hr'⟩ := hr'
  have c1 : ∀ a, r (algebraMap A S a) = algebraMap A (A ⧸ I) a := fun a => by
    rw [Ideal.Quotient.algebraMap_eq]; exact RingHom.congr_fun hr a
  have c2 : ∀ a, r' (algebraMap A S' a) = algebraMap A (A ⧸ I) a := fun a => by
    rw [Ideal.Quotient.algebraMap_eq]; exact RingHom.congr_fun hr' a
  let f : S →ₐ[A] A ⧸ I := { r with commutes' := c1 }
  let g : S' →ₐ[A] A ⧸ I := { r' with commutes' := c2 }
  refine ⟨(Algebra.TensorProduct.productMap f g).toRingHom, ?_⟩
  ext a
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
    Ideal.Quotient.algebraMap_eq]
end LateralTheory.CohomologicalPurity.Hz
