-- Prove2me | solution 1 for GlobalTheory.finiteType_of_finiteType_tensor_nilpotent
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T08:35:27.914628+00:00
-- url     : https://prove2.me/submissions/06588f23-9064-44de-a913-90348faa3700

import Mathlib
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_e4.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyOfFinitePresentationOfNilpotentThickening
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZM GlobalTheory.SiegLev GlobalTheory.SiegelTor
open scoped CategoryTheory.Obj
open scoped TensorProduct
open GlobalTheory
theorem _root_.solution {P A R : Type} [CommRing P] [CommRing A]
    [CommRing R] [Algebra P A] [Algebra P R] (hs : Function.Surjective (algebraMap P R))
    (hn : IsNilpotent (RingHom.ker (algebraMap P R)))
    (h : (Algebra.TensorProduct.includeRight : R →ₐ[P] A ⊗[P] R).toRingHom.FiniteType) :
    Algebra.FiniteType P A := by
  classical
  set I := RingHom.ker (algebraMap P R) with hIdef
  set J : Ideal A := I.map (algebraMap P A) with hJdef
  have hR : Algebra.FiniteType P R :=
    Algebra.FiniteType.of_surjective (Algebra.ofId P R) hs
  have hT : Algebra.FiniteType P (A ⊗[P] R) := by
    have h1 := RingHom.FiniteType.comp h (RingHom.finiteType_algebraMap.mpr hR)
    have h2 : (Algebra.TensorProduct.includeRight : R →ₐ[P] A ⊗[P] R).toRingHom.comp (algebraMap P R) = algebraMap P (A ⊗[P] R) :=
      (Algebra.TensorProduct.includeRight : R →ₐ[P] A ⊗[P] R).comp_algebraMap
    rw [h2] at h1
    exact RingHom.finiteType_algebraMap.mp h1
  let e : (P ⧸ I) ≃ₐ[P] R := Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId P R) hs
  let φ : (A ⧸ J) ≃ₐ[A] A ⊗[P] R :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A I).trans
      (Algebra.TensorProduct.congr AlgEquiv.refl e)
  have hQ : Algebra.FiniteType P (A ⧸ J) := Algebra.FiniteType.equiv hT (φ.symm.restrictScalars P)
  obtain ⟨s, hs'⟩ := hQ.out
  choose lift hlift using fun x : A ⧸ J => Ideal.Quotient.mk_surjective x
  set B := Algebra.adjoin P ((s.image lift : Finset A) : Set A) with hBdef
  have hBJ : ∀ a : A, ∃ b ∈ B, a - b ∈ J := by
    intro a
    have hmem : Ideal.Quotient.mkₐ P J a ∈ B.map (Ideal.Quotient.mkₐ P J) := by
      rw [hBdef, AlgHom.map_adjoin]
      have : (Ideal.Quotient.mkₐ P J) '' ((s.image lift : Finset A) : Set A) = (s : Set (A ⧸ J)) := by
        ext y; simp [hlift]
      rw [this, hs']; trivial
    obtain ⟨b, hb, hb'⟩ := hmem
    refine ⟨b, hb, ?_⟩
    rw [← Ideal.Quotient.eq]
    simpa using hb'.symm
  have key : ∀ n : ℕ, ∀ a : A, ∃ b ∈ B, a - b ∈ J ^ n := by
    intro n
    induction n with
    | zero => intro a; exact ⟨0, B.zero_mem, by simp⟩
    | succ n ih =>
      intro a
      obtain ⟨b, hb, hab⟩ := ih a
      have hstep : ∀ x ∈ J ^ n, ∃ b ∈ B, x - b ∈ J ^ (n + 1) := by
        intro x hx
        rw [hJdef, ← Ideal.map_pow, Ideal.map] at hx
        induction hx using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨i, -, rfl⟩ := hy
          exact ⟨algebraMap P A i, B.algebraMap_mem i, by simp⟩
        | zero => exact ⟨0, B.zero_mem, by simp⟩
        | add y z _ _ h1 h2 =>
          obtain ⟨b1, hb1, e1⟩ := h1
          obtain ⟨b2, hb2, e2⟩ := h2
          refine ⟨b1 + b2, B.add_mem hb1 hb2, ?_⟩
          have h3 : y + z - (b1 + b2) = (y - b1) + (z - b2) := by ring
          rw [h3]; exact add_mem e1 e2
        | smul c y hy h1 =>
          obtain ⟨yb, hyb, e1⟩ := h1
          obtain ⟨bc, hbc, ec⟩ := hBJ c
          have hyJ : y ∈ J ^ n := by rw [hJdef, ← Ideal.map_pow]; exact hy
          refine ⟨bc * yb, B.mul_mem hbc hyb, ?_⟩
          have h3 : c • y - bc * yb = (c - bc) * y + bc * (y - yb) := by rw [smul_eq_mul]; ring
          rw [h3]
          refine add_mem ?_ (Ideal.mul_mem_left _ _ e1)
          rw [pow_succ']; exact Ideal.mul_mem_mul ec hyJ
      obtain ⟨b', hb', h'⟩ := hstep _ hab
      exact ⟨b + b', B.add_mem hb hb', by rw [← sub_sub]; exact h'⟩
  obtain ⟨N, hN⟩ := hn
  refine ⟨⟨s.image lift, ?_⟩⟩
  rw [eq_top_iff]
  intro a _
  obtain ⟨b, hb, hab⟩ := key N a
  have hJN : J ^ N = ⊥ := by
    rw [hJdef, ← Ideal.map_pow, hN, Ideal.zero_eq_bot, Ideal.map_bot]
  rw [hJN, Ideal.mem_bot, sub_eq_zero] at hab
  rw [hab]; exact hb
