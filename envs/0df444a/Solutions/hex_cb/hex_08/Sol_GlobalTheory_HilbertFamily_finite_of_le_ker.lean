-- Prove2me | solution 1 for GlobalTheory.HilbertFamily.finite_of_le_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:49:38.036979+00:00
-- url     : https://prove2.me/submissions/04bffedc-1b14-41d0-b7c6-e6d0ae95124b

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_85.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteSetOfHilbertFunctionsFibres
import Theorems.hex_51.hex_68.Thm_GlobalTheory_HilbertFamily_exists_const_of_isDomain
import Theorems.hex_7d.hex_08.Thm_GlobalTheory_GenericFreeness_IsBasisAway_union


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory
open GlobalTheory.HilbertFamily
open MvPolynomial
namespace GlobalTheory.HilbertFamily
theorem _root_.solution {R σ : Type} [CommRing R] [IsNoetherianRing R] [Finite σ]
    (I : Ideal (MvPolynomial σ R)) (hI : ∀ F ∈ I, ∀ e, homogeneousComponent e F ∈ I)
    (J : Ideal R) :
    {φ : ℕ → ℕ | ∃ (K : Type) (_ : Field K) (x : R →+* K), J ≤ RingHom.ker x ∧
      φ = ZM.dimDeg (I.map (map x))}.Finite := by
  induction J using IsNoetherian.induction with
  | _ J ih =>
  have hlt : ∀ b, b ∉ J → J < J ⊔ Ideal.span {b} := fun b hb =>
    lt_of_le_of_ne le_sup_left fun h =>
      hb (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self b))
  have hle : ∀ (K : Type) [Field K] (x : R →+* K) (b : R), J ≤ RingHom.ker x → x b = 0 →
      J ⊔ Ideal.span {b} ≤ RingHom.ker x := fun K _ x b h hb =>
    sup_le h ((Ideal.span_singleton_le_iff_mem _).2 hb)
  by_cases hJ : Ideal.IsPrime J
  · have hsurj : Function.Surjective (map (σ := σ) (Ideal.Quotient.mk J)) :=
      map_surjective _ Ideal.Quotient.mk_surjective
    obtain ⟨a, ha0, φ₀, h⟩ := exists_const_of_isDomain (I.map (map (Ideal.Quotient.mk J))) (by
      intro F hF e
      obtain ⟨G, hG, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).1 hF
      have : homogeneousComponent e (map (Ideal.Quotient.mk J) G) =
          map (Ideal.Quotient.mk J) (homogeneousComponent e G) := by
        ext d
        simp only [coeff_homogeneousComponent, coeff_map]
        split_ifs <;> simp
      rw [this]
      exact Ideal.mem_map_of_mem _ (hI G hG e))
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    have haJ : a ∉ J := fun h => ha0 (Ideal.Quotient.eq_zero_iff_mem.2 h)
    refine ((ih _ (hlt a haJ)).insert φ₀).subset ?_
    rintro _ ⟨K, _, x, hx, rfl⟩
    by_cases hxa : x a = 0
    · exact Or.inr ⟨K, _, x, hle K x a hx hxa, rfl⟩
    · left
      rw [← h K (Ideal.Quotient.lift J x hx) hxa, Ideal.map_map]
      congr 2
      refine RingHom.ext fun F => ?_
      rw [RingHom.comp_apply, map_map]
      rfl
  · rcases Ideal.not_isPrime_iff.1 hJ with rfl | ⟨b, hb, c, hc, hbc⟩
    · refine Set.finite_empty.subset ?_
      rintro _ ⟨K, _, x, hx, rfl⟩
      have : x 1 = 0 := hx Submodule.mem_top
      simp at this
    · refine ((ih _ (hlt b hb)).union (ih _ (hlt c hc))).subset ?_
      rintro _ ⟨K, _, x, hx, rfl⟩
      have : x b * x c = 0 := by rw [← map_mul]; exact hx hbc
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl ⟨K, _, x, hle K x b hx h, rfl⟩
      · exact Or.inr ⟨K, _, x, hle K x c hx h, rfl⟩
end GlobalTheory.HilbertFamily
