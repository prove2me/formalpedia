-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Hz.sup_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:46:40.715384+00:00
-- url     : https://prove2.me/submissions/ab48fb56-7929-43f6-8b70-52a3152b4936

import Definitions.hex_32.hex_49.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCutDef
import Definitions.hex_ce.hex_96.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSupPf
import Theorems.hex_51.hex_78.Thm_LateralTheory_CohomologicalPurity_Hz_mem_map_of_algHom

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
theorem _root_.solution (hs : ∀ s : S, ∃ a : A, s - algebraMap A S a ∈ I.map (algebraMap A S))
    (hs' : ∀ s : S', ∃ a : A, s - algebraMap A S' a ∈ I.map (algebraMap A S')) (t : S ⊗[A] S') :
    ∃ a : A, t - algebraMap A (S ⊗[A] S') a ∈ I.map (algebraMap A (S ⊗[A] S')) := by
  set J := I.map (algebraMap A (S ⊗[A] S'))
  let R : Subring ((S ⊗[A] S') ⧸ J) := ((Ideal.Quotient.mk J).comp (algebraMap A (S ⊗[A] S'))).range
  have key : ∀ {B : Type} [CommRing B] [Algebra A B]
      (_ : ∀ s : B, ∃ a : A, s - algebraMap A B a ∈ I.map (algebraMap A B)) (f : B →ₐ[A] S ⊗[A] S') (s : B),
      Ideal.Quotient.mk J (f s) ∈ R := by
    intro B _ _ hB f s
    obtain ⟨a, ha⟩ := hB s
    refine ⟨a, ?_⟩
    show Ideal.Quotient.mk J (algebraMap A _ a) = Ideal.Quotient.mk J (f s)
    exact (Ideal.Quotient.eq.2 (mem_map_of_algHom I f ha)).symm
  suffices Ideal.Quotient.mk J t ∈ R by
    obtain ⟨a, ha⟩ := this
    exact ⟨a, Ideal.Quotient.eq.1 ha.symm⟩
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact R.zero_mem
  | tmul s s' =>
    have e : s ⊗ₜ[A] s' = Algebra.TensorProduct.includeLeft (S := A) s * Algebra.TensorProduct.includeRight s' := by
      simp
    rw [e, map_mul]
    exact R.mul_mem (key hs _ s) (key hs' _ s')
  | add x y hx hy => rw [map_add]; exact R.add_mem hx hy
end LateralTheory.CohomologicalPurity.Hz
